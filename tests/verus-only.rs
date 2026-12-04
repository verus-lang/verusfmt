//! Tests of verusfmt behavior in `--verus-only` mode.

use insta::assert_snapshot;

// We use insta tests (http://insta.rs) to manage the correct answers.
// See README.md for details on how to run and update these tests.

fn parse_and_format(s: &str) -> miette::Result<String> {
    verusfmt::run(
        s,
        verusfmt::RunOptions {
            file_name: None,
            run_rustfmt: false,
            rustfmt_config: Default::default(),
            fmt_verus_spec_attr: false,
        },
    )
}

#[test]
fn ignores_verus_tokens_inside_other_macros() {
    let file = "quote_vstd! { vstd =>\n    #vstd::prelude::verus! { #(#ts)* }\n}\n\
quote_vstd!(vstd => [verus! { #(#ts)* }]);\n\
verus! { fn f(){ } }\n";
    assert_snapshot!(parse_and_format(file).unwrap(), @"
    quote_vstd! { vstd =>
        #vstd::prelude::verus! { #(#ts)* }
    }
    quote_vstd!(vstd => [verus! { #(#ts)* }]);
    verus! {

    fn f() {
    }

    } // verus!
    ");
}

#[test]
fn preserves_whitespace_outside_verus_macro() {
    let file = r#"
// A comment.

//! A module comment.

pub fn some_fn() {}
"#;

    assert_snapshot!(parse_and_format(file).unwrap(), @"

    // A comment.

    //! A module comment.

    pub fn some_fn() {}
    ");
}

fn format_spec_attrs(s: &str, run_rustfmt: bool) -> String {
    let options = || verusfmt::RunOptions {
        run_rustfmt,
        fmt_verus_spec_attr: true,
        ..Default::default()
    };
    let formatted = verusfmt::run(s, options()).unwrap();

    assert_eq!(
        verusfmt::run(&formatted, options()).unwrap(),
        formatted,
        "formatting specification attributes must be idempotent"
    );

    formatted
}

#[test]
fn formats_function_and_loop_spec_attributes() {
    let file = r#"#[verus_spec(result => requires x<100, y<100, ensures result==x+y, decreases x,)]
fn sum(x:u32,y:u32)->u32 {
    #[verus_spec(invariant x<100, invariant_except_break y<100, invariant_ensures x+y<200, ensures x==0, decreases x,)]
    while x>0 {}
    x+y
}
"#;

    assert_snapshot!(format_spec_attrs(file, false), @r"
    #[verus_spec(result =>
        requires
            x < 100,
            y < 100,
        ensures
            result == x + y,
        decreases x,
    )]
    fn sum(x:u32,y:u32)->u32 {
        #[verus_spec(
            invariant
                x < 100,
            invariant_except_break
                y < 100,
            invariant_ensures
                x + y < 200,
            ensures
                x == 0,
            decreases x,
        )]
        while x>0 {}
        x+y
    }
    ");
}

#[test]
fn spec_attributes_match_verus_clause_formatting() {
    let clauses = "requires x>0, ensures x<100, returns x+1, decreases x, \
                   opens_invariants none no_unwind";
    let attr = format!("#[verus_spec({clauses})]\nfn f() {{}}\n");
    let verus = parse_and_format(&format!("verus! {{ fn f() {clauses} {{}} }}")).unwrap();
    let expected_clauses = verus
        .split_once("fn f()")
        .unwrap()
        .1
        .split_once("\n{")
        .unwrap()
        .0;

    assert_eq!(
        format_spec_attrs(&attr, false),
        format!("#[verus_spec({expected_clauses}\n)]\nfn f() {{}}\n")
    );
}

#[test]
fn formats_spec_attributes_with_rustfmt() {
    let file = r#"mod nested {
#[verus_spec((a,b) => requires x>0, ensures a<=b,)]
fn pair(x:u32)->(u32,u32){(x,x)}
}
verus! { proof fn lemma() ensures true, {} }
"#;

    assert_snapshot!(format_spec_attrs(file, true), @r"
    mod nested {
        #[verus_spec((a, b) =>
            requires
                x > 0,
            ensures
                a <= b,
        )]
        fn pair(x: u32) -> (u32, u32) {
            (x, x)
        }
    }
    verus! {

    proof fn lemma()
        ensures
            true,
    {
    }

    } // verus!
    ");
}

#[test]
fn spec_attributes_are_opt_in_and_ignore_comments_strings_and_macros() {
    let file = r###"// #[verus_spec(requires x>0,)]
/// #[verus_spec(requires x>0,)]
/* #[verus_spec(requires x>0,)] */
const TEXT: &str = "#[verus_spec(requires x>0,)]";
const RAW: &str = r#"#[verus_spec(requires x>0,)]"#;
quote! { #[verus_spec(requires x>0,)] fn f() {} }
macro_rules! example { () => { #[verus_spec(requires x>0,)] fn f() {} } }
#[unrelated(requires x>0,)]
fn other() {}
#[verus_spec()]
fn empty() {}
#[verus_spec]
fn bare() {}
"###;

    assert_eq!(format_spec_attrs(file, false), file);

    let attr = "#[verus_spec(requires x>0,)]\nfn f() {}\n";
    assert_eq!(parse_and_format(attr).unwrap(), attr);

    let eof_comment = "// #[verus_spec(requires invalid +)]";
    assert_eq!(
        format_spec_attrs(eof_comment, false),
        format!("{eof_comment}\n")
    );
}

#[test]
fn spec_attribute_comments_are_preserved() {
    let file = r#"#[verus_spec(
    // Positive input.
    requires x>0, // Required by the body.
    ensures
        // Positive output.
        result>0,
)]
fn f() {}
"#;

    let formatted = format_spec_attrs(file, false);

    assert!(formatted.contains("// Positive input."));
    assert!(formatted.contains("x > 0,  // Required by the body."));
    assert!(formatted.contains("        // Positive output."));
    assert!(formatted.contains("result > 0,"));

    assert_eq!(format_spec_attrs(file, true), formatted);
}

#[test]
fn invalid_spec_attributes_report_an_error_when_enabled() {
    let file = "#[verus_spec(requires x +)]\nfn f() {}\n";
    let result = verusfmt::run(
        file,
        verusfmt::RunOptions {
            run_rustfmt: false,
            fmt_verus_spec_attr: true,
            ..Default::default()
        },
    );

    assert!(result.is_err());
    assert_eq!(parse_and_format(file).unwrap(), file);
}

#[test]
fn cli_spec_attribute_option_supports_stdin_files_and_check_mode() {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let input = "#[verus_spec(requires x>0,)]\nfn f(x:u32) {}\n";
    let expected = format_spec_attrs(input, false);
    let mut child = Command::new(env!("CARGO_BIN_EXE_verusfmt"))
        .args(["--verus-attrs", "--verus-only"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();

    assert!(output.status.success(), "{:?}", output);
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("spec.rs");
    std::fs::write(&path, input).unwrap();
    let run = |extra_args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_verusfmt"))
            .args(["--verus-attrs", "--verus-only"])
            .args(extra_args)
            .arg(&path)
            .output()
            .unwrap()
    };

    assert!(!run(&["--check"]).status.success());
    assert_eq!(std::fs::read_to_string(&path).unwrap(), input);
    assert!(run(&[]).status.success());
    assert_eq!(std::fs::read_to_string(&path).unwrap(), expected);
    assert!(run(&["--check"]).status.success());

    let idempotency = run(&["-Z", "idempotency-test"]);
    assert!(!idempotency.status.success());
    assert!(String::from_utf8(idempotency.stderr)
        .unwrap()
        .contains("Idempotent run"));
}
