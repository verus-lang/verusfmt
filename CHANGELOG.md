# Unreleased

A log of unreleased changes lives in [`.changelog-unreleased/`](.changelog-unreleased/); to record a new change, add a new file there. All lines from there will be concatenated together when making a new release.

# v0.7.5

* Support `opens_invariants` clauses on closures ([verus-lang/verus#3199](https://github.com/verus-lang/verus/pull/3199)).
* Add support for `const unsafe impl`
* Support generic arguments in associated type bindings, such as `Other<'c> = &'c T`
* Support brace-delimited macro statements followed by a postfix, such as `m! { ... }.is_ok()`

# v0.7.4

* Improve support for generic type bounds
* Handle nested `spec_fn` types in function parameters
* Handle non-Verus macro calls containing `verus!`
* Support numbered fields in record expressions for tuple structs.
* Fix range expression parsing and formatting

# v0.7.3

* Add support for [logically atomic functions](https://verus-lang.github.io/verus/guide/logatom.html)
* Support reading source code from stdin and writing the formatted source to stdout when no input files are specified.
* Allow compiling with `axoupdater` feature disabled
* Support formatting labeled loops
* Improve unexpected-whitespace handling of `--verus-only` outside verus macro

# v0.7.2

* Add support for `const unsafe trait`s

# v0.7.1

* Add support for `--edition` for formatting parts outside `verus!` macro; no defaults changed currently.
* Support `const impl`/`impl const` traits and `[const]` trait bounds (see [verus#2451](https://github.com/verus-lang/verus/pull/2451))

# v0.7.0

* **Breaking change:** Fix unnecessary space after return/break/continue. Previously: `return ;`, more natural current behavior: `return;`.
* Support return pattern values in function signatures (see [verus#2134](https://github.com/verus-lang/verus/pull/2134))

# v0.6.4

* Support trait associated `const` declarations

# v0.6.3

* Add support for `final` expressions (see [verus#2193](https://github.com/verus-lang/verus/pull/2193))

# v0.6.2

* Support parsing raw identifiers (e.g., `r#type`)
* Add support for real literals like `0.1real` (see [verus#2025](https://github.com/verus-lang/verus/pull/2025))

# v0.6.1

* Support parsing compound assignments like `x &= y`
* Improve parsing for underscored literals like `123_456_u64`
* Support parsing escape characters like `\x0C`

# v0.6.0

* Fix accidental attempted `verus!` parse inside comments (fixes [#146](https://github.com/verus-lang/verusfmt/issues/146))
* Fix `no_unwind` parsing when `ensures` ends with a comma (fixes [#150](https://github.com/verus-lang/verusfmt/issues/150))
* Add support for `assume_specification` for constants (see [verus#1825](https://github.com/verus-lang/verus/pull/1825))

# v0.5.7

* Add support for the `default_ensures` syntax (see [verus#1551](https://github.com/verus-lang/verus/pull/1551))

# v0.5.6

* Fix parser for patterns with `@` identifier binding
* Add support for braced syntax for `broadcast use` (see [verus#1571](https://github.com/verus-lang/verus/pull/1571))

# v0.5.5

* Add support for the `axiom` syntax (see [verus#1518](https://github.com/verus-lang/verus/pull/1518))
* Add support for visibility qualifiers on `open` (see [verus#1533](https://github.com/verus-lang/verus/pull/1533))
* Add support for `opens_invariants` set expr notation (see [verus#1502](https://github.com/verus-lang/verus/pull/1502))
* Add support for proof closures (see [verus#1524](https://github.com/verus-lang/verus/pull/1524))

# v0.5.4

* Add support for backslashed character literals (e.g., `\t`, `\\`, `\u{00e9}`, etc.)
* Add support for `uninterp`reted spec functions (see [verus#1473](https://github.com/verus-lang/verus/pull/1473))

# v0.5.3

* Add support for `!is`/`!has` syntax (see [verus#1435](https://github.com/verus-lang/verus/pull/1435))

# v0.5.2

* Fix parser for `assume_specification` to improve support
* Upgrade dependencies

# v0.5.1

* Add support for `returns` clauses (see [verus#1283](https://github.com/verus-lang/verus/pull/1283))
* Add support for `assume_specification` (see [verus#1368](https://github.com/verus-lang/verus/pull/1368))

# v0.5.0

* Improve handling of inner-docstring comments (i.e., `///`-prefixed comments)

# v0.4.3

* Support handling of capturing macros (`macro_pat`) during pattern matches

# v0.4.2

* Improved handling of comments around clauses/stanzas
  - Each comment now maintains loyalty to the clause the user picked it to stay with, rather than automatically migrating to the previous clause in the presence of `assert ... by { ... }`-style constructs
* Support parsing for const generic literals
* Support parsing `opens_invariants` with specific concrete sets

# v0.4.1

* Minor fix to prevent panic on formatting files containing unbalanced parentheses in strings/chars/...

# v0.4.0

* Handle comments inside `&&&`/`|||`-bulleted blocks better

# v0.3.8

* Support dividing statement lists into clauses/stanzas

# v0.3.7

* Support attributes in `broadcast group`s

# v0.3.6

* Support parsing empty requires/ensures/... clauses

# v0.3.5

* Fix incorrect parsing of string literals containing "verus!{"
* Support automatic formatting of the `seq!` macro

# v0.3.4

* Support const generic arguments

# v0.3.3

* Introduce `--update` to update to latest Verusfmt easily
  - Only works on [pre-built binaries](https://github.com/verus-lang/verusfmt?tab=readme-ov-file#installing-and-using-verusfmt), the recommended way to install verusfmt.

# v0.3.2

* Support automatic formatting of the `calc!` macro
* Support for named iterators in `for` loops

# v0.3.1

* Support generic argument binding
  - Useful for associated type constraints, such as `trait Foo<T>: Bar<V = Baz<T>>`

# v0.3.0

* Support attributes on `broadcast group` items
* Improve styling of `broadcast use`s, ensuring trailing newline
* Add support for the `no_unwind` clause on functions

# v0.2.11

* Improve handling of `rustfmt.toml` for non-`verus!` code
  - Rather than picking up `rustfmt.toml` based on working directory, it is now picked up based on the file being formatted. This now matches the search that `rustfmt` itself does.

# v0.2.10

* Add support for `broadcast proof`, `broadcast group`, and `broadcast use` (see [verus#1022](https://github.com/verus-lang/verus/pull/1022))

# v0.2.9

* Add support for `invariant_except_break` clauses, recently added to Verus
* Support arbitrary permutation of clauses in loops, rather than a pre-specified order

# v0.2.8

* Add support for `for` loops with invariants, recently added to Verus
* Improve parsing of range expressions (e.g., `0..(1 + 2)`) that start "float-like"

# v0.2.7

* Improve `verus!{ ... }` macro collapsing inside indented contexts (#39)

# v0.2.6

* When running verusfmt on multiple files, continue attempting files even if one in the middle fails (#37)
* Fix collection of idempotency issues caused by rustfmt (#38)
  - rustfmt would modify code inside of `verus! { ... }` after verusfmt has already formatted it in certain cases
  - Verusfmt now prevents rustfmt from modifying code inside the Verus macro, through a collapse/expand operation  

# v0.2.5

* Fix `FnSpec` parsing
  - Despite Verus having deprecated `FnSpec` with the introduction of `spec_fn`, verusfmt still supports it for projects on older Verus
* Fix idempotency issue of macro-items inside `verus!` inside in-file `mod`ules
* Fix multi-line inline comment treatment
  - Only treat multi-line comments as inline if the entire comment is on a single line

# v0.2.4

* Move verusfmt to the verus-lang organization: https://github.com/verus-lang/verusfmt

# v0.2.3

* Don't drop "?" or "~" from type bounds

# v0.2.2

* Allow (bare) trigger attributes to be inline, rather than always on their own line

# v0.2.1

* Add support for new `spec_fn`
* Update handling for `fn_trait_types`
* Add support for `const` params
* Add support for `opens_invariants`
* Improve handling of complex self-params (e.g., `tracked '&a self`)
* Introduce `#[verusfmt::skip]` (#31)
* Add support for new `->` and `matches` expressions (#32)

# v0.2.0

* Reduce collapsing of various multiple single-line comments
* Fixed extra spaces in if-expressions with negation (#24)
* Fixed precedence for quantifiers and `&&&` and `|||` (#26)
* Handle macro call statements (#27)
* Improved handling of non-inline single-line comments (#28)

# v0.1.6

* Treat comments inside function signatures as inline by default

# v0.1.5

* Improved output for `--check`

# v0.1.4

Initial public release!
