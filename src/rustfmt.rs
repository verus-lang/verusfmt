//! Utilities to run rustfmt in such a way that it doesn't interfere with the formatting verusfmt
//! has done.

use std::io::Write;
use std::process::{Command, Stdio};

use pest::Parser;
use pest_derive::Parser;

use fs_err as fs;

#[derive(Parser)]
#[grammar = "verus-minimal.pest"]
pub struct MinimalVerusParser;

/// The position after the line break at `pos`, if there is one.
fn skip_newline(s: &str, pos: usize) -> usize {
    let rest = &s[pos..];
    pos + if rest.starts_with("\r\n") {
        2
    } else {
        rest.starts_with('\n') as usize
    }
}

/// Run rustfmt, only on code outside the `verus!` macro.
///
/// Convenience wrapper around [`RustFmtConfig`]. Equivalent to `RustFmtConfig::default().run(s)`.
pub fn rustfmt(s: &str) -> Option<String> {
    RustFmtConfig::default().run(s)
}

/// Options to pass to `rustfmt`
#[derive(Clone)]
pub struct RustFmtConfig {
    /// If set, explicitly provides the specified `rustfmt.toml` configuration to rustfmt;
    /// otherwise, uses the default behavior (i.e., picking up `rustfmt.toml` if it exists from
    /// the file's directory or ancestors)
    pub rustfmt_toml: Option<String>,
    /// Rust edition for parts outside the Verus macro.
    pub edition: String,
}

impl Default for RustFmtConfig {
    fn default() -> Self {
        Self {
            rustfmt_toml: None,
            edition: "2021".to_string(),
        }
    }
}

impl RustFmtConfig {
    pub fn run(&self, s: &str) -> Option<String> {
        rustfmt_with_config(s, self)
    }
}

/// Run rustfmt, only on code outside the `verus!` macro.
fn rustfmt_with_config(s: &str, config: &RustFmtConfig) -> Option<String> {
    let parsed_file = MinimalVerusParser::parse(Rule::file, s)
        .expect("Minimal parsing should never fail. If it did, please report this as an error.")
        .next()
        .expect("There will be exactly one `file` rule matched in a valid parsed file")
        .into_inner();

    let mut folded_verus_macro_invocations = vec![];
    let mut collapsed_input = String::new();
    // The grammar skips whitespace between pairs; copy it from the source so that it is kept.
    let mut copied_until = 0;

    for pair in parsed_file {
        let span = pair.as_span();
        let rule = pair.as_rule();
        match rule {
            Rule::EOI => {
                // End of input, do nothing
            }
            Rule::WHITESPACE => {
                unreachable!("All whitespace should be auto-eaten")
            }
            Rule::non_verus | Rule::COMMENT => {
                collapsed_input += &s[copied_until..span.end()];
                copied_until = span.end();
            }
            Rule::verus_macro_use => {
                collapsed_input += &s[copied_until..span.start()];
                folded_verus_macro_invocations.push(pair.as_str().trim());
                collapsed_input += "verus!{}\n";
                copied_until = skip_newline(s, span.end());
            }
            _ => {
                unreachable!("Unexpected rule: {:?}", rule)
            }
        }
    }

    // rustfmt keeps a leading blank line before an indented item, then drops it on the next run
    let formatted = run_rustfmt(collapsed_input.trim_start(), config)?;

    let parsed_file = MinimalVerusParser::parse(Rule::file, &formatted)
        .expect("Minimal parsing should never fail. If it did, please report this as an error.")
        .next()
        .expect("There will be exactly one `file` rule matched in a valid parsed file")
        .into_inner();

    let mut folded_verus_macro_invocations = folded_verus_macro_invocations.into_iter();
    let mut final_output = String::new();

    let mut immediately_after_verus_macro = false;
    let mut copied_until = 0;
    for pair in parsed_file {
        let rule = pair.as_rule();
        let span = pair.as_span();
        match rule {
            Rule::EOI => {
                // End of input, do nothing
            }
            Rule::WHITESPACE => {
                unreachable!("All whitespace should be auto-eaten")
            }
            Rule::non_verus | Rule::COMMENT => {
                if immediately_after_verus_macro {
                    if pair.as_str().trim_start().starts_with('}') && final_output.ends_with("    ")
                    {
                        // dedent once
                        for _ in 0..4 {
                            final_output.pop();
                        }
                    }
                    immediately_after_verus_macro = false;
                }
                final_output += &formatted[copied_until..span.end()];
                copied_until = span.end();
            }
            Rule::verus_macro_use => {
                final_output += &formatted[copied_until..span.start()];
                let trailing_line = final_output
                    .rfind('\n')
                    .map(|i| &final_output[i + 1..])
                    .unwrap_or("")
                    .to_string();
                let trailing_whitespace = if trailing_line.chars().all(char::is_whitespace) {
                    trailing_line
                } else {
                    String::new()
                };
                final_output += folded_verus_macro_invocations.next().unwrap();
                final_output += "\n";
                final_output += &trailing_whitespace;
                immediately_after_verus_macro = true;
                copied_until = skip_newline(&formatted, span.end());
            }
            _ => {
                unreachable!("Unexpected rule: {:?}", rule)
            }
        }
    }

    // Sanity check that we haven't dropped Verus code anywhere
    assert_eq!(folded_verus_macro_invocations.next(), None);

    Some(final_output)
}

fn run_rustfmt(s: &str, config: &RustFmtConfig) -> Option<String> {
    let mut rustfmt = Command::new("rustfmt");

    // Set up standard arguments we always pass
    rustfmt
        .arg("--emit=stdout")
        .arg(format!("--edition={}", config.edition));

    // If we need to, explicitly set up the rustfmt.toml file
    let tempdir = config.rustfmt_toml.as_ref().map(|toml| {
        let tempdir = tempfile::Builder::new()
            .prefix("verusfmt")
            .tempdir()
            .unwrap();
        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(tempdir.path().join("rustfmt.toml"))
            .unwrap()
            .write_all(toml.as_bytes())
            .unwrap();
        rustfmt.arg("--config-path").arg(tempdir.path());
        tempdir
    });

    let mut proc = rustfmt
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .ok()?;

    proc.stdin
        .as_mut()
        .unwrap()
        .write_all(s.as_bytes())
        .unwrap();

    let output = proc.wait_with_output().ok()?;
    drop(tempdir);
    if output.status.success() {
        Some(String::from_utf8(output.stdout).unwrap())
    } else {
        eprintln!(
            "\nrustfmt failed! {}\n\tConsider running with --verus-only\n",
            String::from_utf8(output.stderr).unwrap()
        );
        None
    }
}
