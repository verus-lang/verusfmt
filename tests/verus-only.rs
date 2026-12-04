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
        "formatting Verus annotations must be idempotent"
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

    let input = "#[verus_spec(requires x>0,)]\nfn f(x:u32) {\n\
                 proof!{assert(x>0);}\n\
                 proof_decl!{let ghost y=x as int;}\n\
                 proof_with!(Tracked(y),Ghost(x)=>Ghost(z));\n}\n";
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

#[test]
fn formats_proof_statements_and_declarations() {
    let file = r#"fn f(x:u32) {
    proof_decl!{let ghost mut y=x as int;let tracked z=token;}
    proof!{
        assert(y==x as int);

        assert forall|i:int| 0<=i<x ==> i<y by { assert(i<y); }
        proof!{assert(y>=0);}
    }
}
"#;

    assert_snapshot!(format_spec_attrs(file, false), @r"
    fn f(x:u32) {
        proof_decl! {
            let ghost mut y = x as int;
            let tracked z = token;
        }
        proof! {
            assert(y == x as int);

            assert forall|i: int| 0 <= i < x ==> i < y by {
                assert(i < y);
            }
            proof! {
                assert(y >= 0);
            }
        }
    }
    ");
}

#[test]
fn formats_proof_with_inputs_outputs_and_follow_expressions() {
    let file = r#"fn f() {
    proof_with!(Tracked(&mut token),Ghost(x+1)=>(Tracked(out),Ghost(y))|=Ghost(z+2));
    proof_with!(|=Ghost(x+1));
    proof_with!{p:Tracked(token),g:Ghost(x+1)}
    proof_with!{=>(Ghost(y),Tracked(z))}
    proof_with![Tracked(token)=>Tracked(out)];
    proof_with!();
    proof_with!(
        Tracked(a_very_long_token_name_that_requires_the_arguments_to_wrap),
        Ghost(another_very_long_ghost_argument_name_that_requires_wrapping)
        => (Tracked(output_token), Ghost(output_value))
    );
}
"#;

    assert_snapshot!(format_spec_attrs(file, false), @r"
    fn f() {
        proof_with!(Tracked(&mut token), Ghost(x + 1) => (Tracked(out), Ghost(y)) |= Ghost(z + 2));
        proof_with!(|= Ghost(x + 1));
        proof_with! { p: Tracked(token), g: Ghost(x + 1) }
        proof_with! { => (Ghost(y), Tracked(z)) }
        proof_with![Tracked(token) => Tracked(out)];
        proof_with!();
        proof_with!(
            Tracked(a_very_long_token_name_that_requires_the_arguments_to_wrap),
            Ghost(another_very_long_ghost_argument_name_that_requires_wrapping),
            => (Tracked(output_token), Ghost(output_value))
        );
    }
    ");
    format_spec_attrs(file, true);
}

#[test]
fn proof_macros_use_verus_statement_formatting() {
    let body = "let ghost x=seq![1,2,3]; assert(x.len()==3);";
    let verus = parse_and_format(&format!("verus! {{ proof fn f() {{ {body} }} }}")).unwrap();
    let expected_body = verus
        .split_once("proof fn f() {\n")
        .unwrap()
        .1
        .split_once("\n}")
        .unwrap()
        .0;

    for name in ["proof", "proof_decl"] {
        assert_eq!(
            format_spec_attrs(&format!("{name}!{{{body}}}\n"), false),
            format!("{name}! {{\n{expected_body}\n}}\n")
        );
    }
}

#[test]
fn proof_macros_are_opt_in_inside_and_outside_verus() {
    let macro_call = "proof!{assert(1+1==2);}";
    let file = format!("fn f() {{ {macro_call} }}\n");

    assert_eq!(parse_and_format(&file).unwrap(), file);
    assert_eq!(
        format_spec_attrs(&file, true),
        "fn f() {\n    proof! {\n        assert(1 + 1 == 2);\n    }\n}\n"
    );

    let verus = format!("verus! {{ proof fn f() {{ {macro_call} }} }}");
    assert!(parse_and_format(&verus).unwrap().contains(macro_call));
    assert!(
        format_spec_attrs(&verus, false).contains("proof! {\n        assert(1 + 1 == 2);\n    }")
    );
}

#[test]
fn proof_macro_scanning_preserves_unrelated_tokens() {
    let file = r###"// proof!{invalid +}
/// proof_decl!{invalid +}
/* proof_with!(invalid +) */
const TEXT: &str = "proof!{invalid +}";
const RAW: &str = r#"proof_with!(invalid +)"#;
quote! { proof!{invalid +} proof_decl!{invalid +} }
macro_rules! example { () => { proof!{invalid +} } }
other_proof!{invalid +}
proof_with_other!(invalid +);
"###;

    assert_eq!(format_spec_attrs(file, false), file);
}

#[test]
fn invalid_proof_macros_report_errors_when_enabled() {
    for file in [
        "proof!{assert(x +);}\n",
        "proof_decl!{let ghost x=;}\n",
        "proof_with!(Tracked(x)=>)\n",
    ] {
        assert!(verusfmt::run(
            file,
            verusfmt::RunOptions {
                run_rustfmt: false,
                fmt_verus_spec_attr: true,
                ..Default::default()
            }
        )
        .is_err());
        assert_eq!(parse_and_format(file).unwrap(), file);
    }
}

#[test]
fn formats_spec_attribute_with_tracked_parameter() {
    let file = r#"#[verus_spec(
        with Tracked(perm): Tracked<&mut FracTypedPerm<PageStorageType>>
        requires
            pi.spec_order() < MAX_ORDER,
            old(self).writable_page_info(pfn, *old(perm)),
        ensures
            old(self).ens_write_page_info(*final(self), pfn, pi, *old(perm), *final(perm)),
    )]
fn write_page_info() {}
"#;

    let expected = r#"#[verus_spec(
    with
        Tracked(perm): Tracked<&mut FracTypedPerm<PageStorageType>>,
    requires
        pi.spec_order() < MAX_ORDER,
        old(self).writable_page_info(pfn, *old(perm)),
    ensures
        old(self).ens_write_page_info(*final(self), pfn, pi, *old(perm), *final(perm)),
)]
fn write_page_info() {}
"#;

    assert_eq!(format_spec_attrs(file, false), expected);
    assert_eq!(format_spec_attrs(file, true), expected);
}

#[test]
fn formats_spec_attribute_with_ghost_inputs_and_output() {
    let file = r#"#[verus_spec(ret =>
        with Tracked(y):Tracked<&mut int>,Ghost(w):Ghost<u64> -> z:Ghost<u32>
        requires x<100,
        ensures ret==x, z==x,
)]
fn f(x: u32) -> u32 { x }
"#;

    let formatted = format_spec_attrs(file, false);

    assert!(formatted.contains("        Tracked(y): Tracked<&mut int>,"));
    assert!(formatted.contains("        Ghost(w): Ghost<u64>,"));
    assert!(formatted.contains("        -> z: Ghost<u32>"));
    format_spec_attrs(file, true);
}

#[test]
fn formats_spec_attribute_with_multiple_ghost_outputs() {
    let file = r#"#[verus_spec(ret =>
        with -> y:Ghost<u8>,z:Ghost<u32>
        ensures ret==1u64,y@==3u8,z@==2u32,
)]
fn f() -> u64 {
    proof_with!{|=(Ghost(3u8),Ghost(2u32))}
    1
}
"#;

    let formatted = format_spec_attrs(file, false);

    assert!(formatted.contains("-> y: Ghost<u8>, z: Ghost<u32>"));
    assert!(formatted.contains("proof_with! { |= (Ghost(3u8), Ghost(2u32)) }"));
    format_spec_attrs(file, true);
}

#[test]
fn proof_macro_comments_and_delimiters_are_preserved() {
    let file = r#"fn f() {
    proof! {
        // A proof comment.
        assert(x>0); // Keep this inline.
    }
    proof_decl!(let ghost x=1;);
    proof![assert(x>0);];
    proof_with!(
        // Extra inputs.
        Tracked(token), // Keep the token.
        Ghost(x)
        => // Extra outputs.
        (Tracked(out), Ghost(y))
    );
    proof_with!(Ghost(x) // Last argument.
    );
    proof_with!( // First argument.
        Ghost(x)
    );
    proof_with!(|= // Follow expression.
        Ghost(x)
    );
}
"#;

    let formatted = format_spec_attrs(file, false);

    assert!(formatted.contains("// A proof comment."));
    assert!(formatted.contains("assert(x > 0);  // Keep this inline."));
    assert!(formatted.contains("proof_decl!(\n"));
    assert!(formatted.contains("proof![\n"));
    assert!(formatted.contains("// Extra inputs."));
    assert!(formatted.contains("Tracked(token),  // Keep the token."));
    assert!(formatted.contains("// Extra outputs."));
    assert!(formatted.contains("(Tracked(out), Ghost(y))"));
    assert!(formatted.contains("// Last argument."));
    assert!(formatted.contains("// First argument."));
    assert!(formatted.contains("// Follow expression."));
    format_spec_attrs(file, true);
}

#[test]
fn proof_macros_and_verus_macros_survive_rustfmt_together() {
    let file = r#"fn f() {
    proof!{assert(true);}
    verus! { proof fn lemma() ensures true, {} }
    proof_decl!{let ghost x=1;}
    proof_with!(Ghost(x)=>Ghost(y));
}
"#;

    let formatted = format_spec_attrs(file, true);

    assert!(formatted.contains("proof! {\n        assert(true);\n    }"));
    assert!(formatted.contains("proof fn lemma()"));
    assert!(formatted.contains("proof_decl! {\n        let ghost x = 1;\n    }"));
    assert!(formatted.contains("proof_with!(Ghost(x) => Ghost(y));"));
}
