# sml-parsec

[![CI](https://github.com/sjqtentacles/sml-parsec/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-parsec/actions/workflows/ci.yml)

Parser combinators for Standard ML, generic over the input stream, with
position tracking and precise error reporting.

`sml-parsec` is a small applicative/monadic parser-combinator library in the
tradition of Haskell's Parsec. You build parsers compositionally from tiny
primitives, and the library tracks source positions and collects the labels
of the alternatives that failed, so a failure says where it happened and what
was expected there (see [Error messages](#error-messages)).

As of **v0.3.0** the core is a functor `ParsecFn (S : STREAM)` over an abstract
input `STREAM`, so the same combinators parse character streams, token streams
produced by a separate lexer, or anything else you can express as `uncons`. For
the common case of parsing strings, use the ready-made `CharParsec` structure,
which also bundles a [lexer/token kit](#lexer--token-kit) and an
[expression-parser builder](#expression-parser-builder), and for whole
languages there is a [token parser](#token-parser) generated from a
description of the comment and identifier syntax. Every operator has a
[prefix-named alias](#zero-fixity-ergonomics) so grammars can be written with no
`infix` declarations at all.

> **Breaking change in v0.3.0.** The old `structure Parsec` (string-only) is
> gone. For string parsing, `open CharParsec` instead of `open Parsec` -- the
> combinator and primitive names are unchanged, so existing grammars port by
> changing only that one line. `runParser` still takes a `string` in
> `CharParsec`. To parse other streams, instantiate `ParsecFn` with your own
> `STREAM`.

## The STREAM model

A parser runs over a value satisfying the `STREAM` signature:

```sml
signature STREAM = sig
  type stream
  type item
  type pos = { line : int, col : int, off : int }
  val uncons   : stream -> (item * stream) option
  val pos      : stream -> pos
  val showItem : item -> string
  val showPos  : pos -> string
end
```

`ParsecFn (S : STREAM)` yields the generic `PARSEC` core (sequencing, choice,
repetition, plus the two stream primitives `anyItem` and `sat`). `pos` is a
single concrete record shared by all streams: `off` gives the total order used
to report the furthest failure; `line`/`col` are for messages. The library
ships two instances:

- `CharStream : CHAR_STREAM` (item = `char`) with real line/column tracking,
  wrapped by `CharParsec` which adds `char`, `string`, `digit`, `integer`, ...
  and a `string`-based `runParser`. Build one with `CharStream.fromString s`,
  or `CharStream.fromStringAt pos s` to start at a given line, column and
  offset; `CharStream.advance n` and `CharStream.remaining` move a cursor and
  read what is left.
- `ListStream` (a functor `(type t val show : t -> string)`, result signature
  `LIST_STREAM`) for parsing a list of tokens; `off`/`col` are the token
  index. Build one with `fromList`; `remaining` gives the unread tokens.

Both stream types are also concrete records, so the literals
`{ src = s, pos = { line = 1, col = 1, off = 0 } }` and
`{ toks = ts, idx = 0 }` keep working.

## Semantics

Choice (`<|>`) is **ordered** and committed-on-consume, exactly like Parsec:

- `p <|> q` tries `q` only if `p` failed **without consuming input**.
- If `p` failed having already consumed input, that failure is propagated (the
  parser is "committed"). This keeps error messages precise.
- Wrap a parser in `try` to make its failure non-consuming, so a surrounding
  `<|>` can recover and try the alternative.

`CharParsec.string` is atomic: a partial match fails without consuming, so you
rarely need `try` around it.

The repeating combinators always terminate: an iteration that succeeds without
consuming input ends the repetition.

## Error messages

A failed parse returns `Err e` with
`e : { pos : pos, expected : string list, msg : string option }`.

- `pos` is where the failure happened. When several alternatives of `<|>` fail
  without consuming, the one that got furthest is kept, and alternatives that
  failed at the same place pool their `expected` labels (each label once).
- `expected` holds labels: `char #"x"` is labelled `'x'`, `string "let"` is
  `"let"`, `digit` is `digit`, and `p <?> "name"` relabels `p`. A bare `sat`,
  `oneOf` or `noneOf` has no label, so on its own it reports "unexpected
  input"; give it one with `<?>`.
- `msg` is set by `fail m` (and `unexpected what`, which is
  `fail ("unexpected " ^ what)`) and takes the place of the expected list.
- The item actually found is not recorded. To mention it, look at it:
  `lookAhead anyItem >>= (fn x => unexpected (showItem x))`.

`errorToString e` renders one line, always as "line L, column C":

```
parse error at line 1, column 5: expected digit or '('
```

`errorMessage e` is the part after the colon and `showPos (#pos e)` is the
stream's own rendering of a position (`token 3` for a `ListStream`), for
building a message in another shape. For text input, `errorPretty` draws the
error against its source line (tabs in the line are repeated under it, so the
caret stays aligned; the caret is placed by bytes, so multi-byte UTF-8 before
the error shifts it):

```sml
errorPretty { file = SOME "demo.txt", source = src } e
```

```
demo.txt:1:5: expected digit or '('
  1 | 2 + * 3
    |     ^
```

Errors can also be handled inside a grammar:

| combinator | type | what it does |
| --- | --- | --- |
| `region` | `(error -> error) -> 'a parser -> 'a parser` | rewrite the error of a failing parser (add context, move the position) |
| `observing` | `'a parser -> 'a result parser` | never fails: yields `Ok v` or `Err e`; after `Err` no input is consumed |
| `withRecovery` | `(error -> 'a parser) -> 'a parser -> 'a parser` | on failure, rewind to where the parser started and run a recovery parser; if that fails too, the first error is reported |

```sml
(* skip a broken statement up to its ';' and keep going *)
val stmt  = lexeme integer <* symbol ";"
val stmts = many (withRecovery (fn _ => skipManyTill anyChar (symbol ";") >> return ~1)
                               stmt)
val Ok [1, ~1, 3] = parse stmts "1; x2; 3;"
```

## Operators and infix status

The operator-named values (`>>=`, `>>`, `<*`, `<*>`, `<$>`, `<|>`, `<?>`) are
exported as ordinary identifiers. Before using them in infix position, declare
their fixity (these match what the library uses internally):

```sml
infix 1 >>= >>
infix 1 <*
infix 4 <*> <$>
infixr 1 <|>
infix 0 <?>
open CharParsec
```

### Zero-fixity ergonomics

If you would rather not declare any fixities, every operator has a curried,
prefix-named alias, so a whole grammar can be written without an `infix` block:

| operator | alias | type |
| --- | --- | --- |
| `>>=` | `andThen`  | `'a parser -> ('a -> 'b parser) -> 'b parser` |
| `>>`  | `seqRight` | `'a parser -> 'b parser -> 'b parser` |
| `<*`  | `seqLeft`  | `'a parser -> 'b parser -> 'a parser` |
| `<*>` | `ap`       | `('a -> 'b) parser -> 'a parser -> 'b parser` |
| `<$>` | `map`      | `('a -> 'b) -> 'a parser -> 'b parser` |
| `<|>` | `orElse`   | `'a parser -> 'a parser -> 'a parser` |
| `<?>` | `label`    | `'a parser -> string -> 'a parser` |

```sml
open CharParsec   (* no infix declarations needed *)

(* a signed integer, then end of input *)
val signedInt = orElse (seqRight (char #"~") (map (fn n => ~n) integer)) integer
val full      = seqLeft (seqRight spaces signedInt) eof
val Ok n      = runParser full "~42"   (* n = ~42 *)
```

## Portability

Pure Standard ML using only the Basis library. Verified on:

- **MLton**
- **Poly/ML**

The sources are shared via an [ML Basis](http://mlton.org/MLBasis) (`.mlb`)
file. MLton consumes it natively; for Poly/ML the test target simply `use`s
the sources in order.

### Integers and cross-compiler determinism

MLton's default `int` is 32-bit while Poly/ML's is wider (63-bit in a default
build, arbitrary precision if Poly/ML was configured that way), so a naive
digit-to-`int` conversion diverges on large values — it raises `Overflow`
under MLton but succeeds under Poly/ML. To keep parsing deterministic across
compilers:

- **`integerInf : IntInf.int parser`** parses arbitrary-precision integers
  exactly, never overflows, and yields the same value on both compilers. Prefer
  it for any input that may exceed the host `Int` range (ids, timestamps, …).
- **`integer : int parser`** is a convenience that narrows to the host `int`;
  an out-of-range literal fails the parse (returns `Err`) rather than raising.
  Which literals are out of range still depends on the compiler.
- **`intBounded (lo, hi)`** from the [token parser](#token-parser) checks an
  explicit range instead, so with bounds inside 32 bits it accepts exactly the
  same input on both compilers.

Both `integer` and `integerInf` read their own leading `-` or `~`. Next to a
`Prefix` minus in an expression table that means "--5" is one operator applied
to the literal -5, and "- - 5" needs two prefix operators (which
`buildExpressionParserStrict` reads and `buildExpressionParser` does not).

## Building and testing

```sh
make test             # build + run the suite under MLton (default)
make test-poly        # run the suite under Poly/ML
make verify-identical # check both print byte-identical output
make all-tests        # all three of the above
make example          # build + run examples/demo.sml (MLton)
make example-poly     # run it under Poly/ML
make clean
```

## Installing with smlpkg

`sml-parsec` follows the conventions of the
[`smlpkg`](https://github.com/diku-dk/smlpkg) package manager. There is no
registry or account to sign up for -- packages are referenced directly by
their git URL. In your own project's directory:

```sh
smlpkg add github.com/sjqtentacles/sml-parsec
smlpkg sync
```

This downloads the library into `lib/github.com/sjqtentacles/sml-parsec/`.
Reference it from your own `.mlb` with a relative path to `parsec.mlb`:

```
lib/github.com/sjqtentacles/sml-parsec/parsec.mlb
```

For Poly/ML, `use` the sources in dependency order:

```sml
use "lib/github.com/sjqtentacles/sml-parsec/stream.sig";
use "lib/github.com/sjqtentacles/sml-parsec/parsec.sig";
use "lib/github.com/sjqtentacles/sml-parsec/parsecfn.sml";
use "lib/github.com/sjqtentacles/sml-parsec/charstream.sml";
use "lib/github.com/sjqtentacles/sml-parsec/charparseccore.sml";
use "lib/github.com/sjqtentacles/sml-parsec/charparsec.sig";
use "lib/github.com/sjqtentacles/sml-parsec/charparsec.sml";
use "lib/github.com/sjqtentacles/sml-parsec/expr.sig";
use "lib/github.com/sjqtentacles/sml-parsec/exprfn.sml";
use "lib/github.com/sjqtentacles/sml-parsec/charexpr.sml";
use "lib/github.com/sjqtentacles/sml-parsec/tokenparser.sig";    (* optional *)
use "lib/github.com/sjqtentacles/sml-parsec/tokenparserfn.sml";  (* optional *)
use "lib/github.com/sjqtentacles/sml-parsec/tokenstream.sml";  (* optional *)
```

## Usage

A whitespace-tolerant arithmetic evaluator with correct precedence and
left-associativity, in a few lines (note `open CharParsec`):

```sml
infix 1 >>= >>
infix 1 <*
infix 4 <*> <$>
infixr 1 <|>
infix 0 <?>
open CharParsec

fun calc () =
  let
    val addop = token ((char #"+" >> return (op +)) <|> (char #"-" >> return (op -)))
    val mulop = token ((char #"*" >> return (op * )) <|> (char #"/" >> return (op div)))
    fun expr () = chainl1 (delay term) addop
    and term () = chainl1 (delay factor) mulop
    and factor () =
          token integer
          <|> between (token (char #"(")) (token (char #")")) (delay expr)
  in
    spaces >> (delay expr <* eof)
  end

val Ok n = runParser (calc ()) "2 * (3 + 4) - 1"   (* n = 13 *)
```

Note `delay : (unit -> 'a parser) -> 'a parser`, which ties recursive grammar
knots when the parser type is abstract.

Inspecting errors:

```sml
case runParser (calc ()) "1 + * 2" of
    Ok n  => print (Int.toString n ^ "\n")
  | Err e => print (errorToString e ^ "\n")
(* parse error at line 1, column 5: ... *)
```

## Lexer / token kit

`CharParsec` ships a small lexer kit so you do not have to hand-roll the usual
whitespace and punctuation plumbing. A *lexeme* is a parser that skips trailing
whitespace; `lexeme` is the canonical name (the old `token` is kept as an
alias).

```sml
open CharParsec

val ident = identifier Char.isAlpha Char.isAlphaNum   (* first/rest predicates *)

(* parse `let x = (1, 2, 3)` shapes *)
val binding =
  keyword "let" >> ident >>= (fn name =>
    symbol "=" >> parens (commaSep (lexeme integer)) >>= (fn nums =>
      return (name, nums)))

val Ok ("x", [1,2,3]) = parse binding "let x = (1, 2, 3)"
```

Kit members: `lexeme` (= `token`), `symbol`, `parens` / `brackets` / `braces`,
`identifier`, `keyword` (rejects e.g. `lettuce` for keyword `let`),
`commaSep` / `commaSep1`, `semiSep` / `semiSep1`. The `parse` driver skips
leading whitespace, runs the parser, and requires end of input -- unlike
`runParser`, which permits trailing input.

Character classes follow Text.Parsec.Char: `space`, `newline`, `crlf`,
`endOfLine`, `tab`, `upper`, `lower`, `alphaNum`, `hexDigit`, `octDigit`, each
with a label for error messages, and `stringCI` matches a literal ignoring
ASCII case. For runs of characters, `takeWhile`, `takeWhile1` and `skipWhile`
scan the source string by index and return one substring, instead of building
a list one `sat` at a time:

```sml
val word   = takeWhile1 Char.isAlpha <?> "word"
val Ok "hello" = runParser word "hello world"
val line   = takeWhile (fn c => c <> #"\n" andalso c <> #"\r") <* endOfLine
```

This kit skips `Char.isSpace` only and `keyword` checks `Char.isAlphaNum`
only. For a language with comments, or with other identifier characters, use
the token parser below.

## Token parser

`TokenParserFn` builds a lexer from a description of a language, in the spirit
of Text.Parsec.Token. Every token parser skips the white space **and
comments** after the token, and `reserved` and `reservedOp` check what follows
using the language's own identifier and operator characters. A token parser
that does not find its token fails without consuming, so tokens can be
alternatives of `<|>` without `try`. Malformed input is a committed failure
instead: `charLiteral` and `stringLiteral` commit once their opening quote is
read (a bad escape or a missing closing quote is reported as such), and any
token followed by a block comment that is never closed fails with
"unterminated block comment". The parsers are ordinary `CharParsec` parsers.

```sml
structure Tok = TokenParserFn
  (val def = { lineComment = "--",                 (* "" for none *)
               blockComment = SOME ("{-", "-}"),   (* NONE for none *)
               nestedComments = true,
               identStart = fn c => Char.isAlpha c orelse c = #"_",
               identLetter = fn c => Char.isAlphaNum c orelse c = #"_",
               reserved = ["let", "in"],
               opLetter = fn c => CharVector.exists (fn x => x = c) "+-*/=<>",
               reservedOps = ["="],
               caseSensitive = true })

open CharParsec
val binding =
  Tok.reserved "let" >> Tok.identifier >>= (fn name =>
    Tok.reservedOp "=" >> Tok.natural >>= (fn n => return (name, n)))

val Ok ("x", 255) =
  runParser (Tok.whiteSpace >> (binding <* eof)) "let x {- the answer -} = 0xFF -- done"
```

| parser | reads |
| --- | --- |
| `whiteSpace` | white space and comments; fails only on an unterminated block comment |
| `lexeme p`, `symbol s` | `p` (or the text `s`), then `whiteSpace` |
| `identifier` | a name that is not a reserved word |
| `reserved s` | exactly the name `s` (`reserved "let"` rejects `lettuce` and `let_x`) |
| `operator` | a run of operator characters that is not a reserved operator |
| `reservedOp s` | exactly the operator `s` (`reservedOp "="` rejects `==`) |
| `natural`, `integer` | `IntInf.int`: decimal, `0x` hexadecimal or `0o` octal; `integer` takes a leading `-` or `+` |
| `decimal`, `hexadecimal`, `octal` | bare digits of one base, no prefix, not lexemes |
| `intBounded (lo, hi)` | an `integer` inside the inclusive range, as an `int`; otherwise "integer literal out of range" |
| `floatText` | the text of a float literal (`1.5`, `2e10`, `6.02E+23`), unconverted |
| `charLiteral`, `stringLiteral` | `'a'` and `"text"` with escapes decoded |
| `parens`, `braces`, `angles`, `brackets` | a parser between the bracket symbols |
| `semi`, `comma`, `colon`, `dot` | the punctuation symbols |
| `semiSep`, `semiSep1`, `commaSep`, `commaSep1` | separated lists |

Literal escapes: `\a \b \f \n \r \t \v \\ \" \'`, control characters `\^@` to
`\^_`, and character codes in decimal (`\65`), hexadecimal (`\x41`) or octal
(`\o101`) up to 255. A numeric escape takes every digit that follows (the
Haskell rule, not SML's fixed three digits), so strings also take `\&`
(nothing; it ends a numeric escape) and a gap of white space between two
backslashes. Setting `caseSensitive = false` matches reserved words in any
ASCII case. Where the line-comment marker is a prefix of the block-comment
opener (`--` and `--[[`), the longer one wins.

## Expression parser builder

`buildExpressionParser` turns a precedence table into a parser, so you do not
have to write the `chainl1` / `chainr1` ladder by hand. It is a functor
`ExprParserFn (P : PARSEC)`; the character instance is `CharExpr`, whose parsers
unify with `CharParsec`'s.

```sml
open CharParsec
open CharExpr   (* assoc, the `operator` constructors, buildExpressionParser *)

(* table is HIGHEST precedence first *)
fun mulop () = lexeme (char #"*") >> return (op * )
fun addop () = lexeme (char #"+") >> return (op +)
fun subop () = lexeme (char #"-") >> return (op -)
fun table () =
  [ [ Infix (mulop (), LeftAssoc) ],
    [ Infix (addop (), LeftAssoc), Infix (subop (), LeftAssoc) ] ]
fun factor () = lexeme integer <|> parens (delay exprP)
and exprP () = buildExpressionParser (table ()) (delay factor)

val Ok 14 = parse (delay exprP) "2 + 3 * 4"
```

`operator` covers `Infix of (... ) parser * assoc` (with
`assoc = LeftAssoc | RightAssoc | NonAssoc`), `Prefix`, and `Postfix`, so
right-associative operators (`Infix (powop, RightAssoc)`) and prefix unary
operators (`Prefix negate`) drop straight into the table.

A group should hold infix operators of one associativity. There are two
builders, which take the same table and differ at the edges:

| | `buildExpressionParser` | `buildExpressionParserStrict` |
| --- | --- | --- |
| group mixing associativities | not checked: left-associative operators bind tightest, then right, then non-associative | parse error: "ambiguous use of a left associative operator" (or right / non), reported at the operator |
| `a < b < c` with `<` `NonAssoc` | reads `a < b` and leaves `< c` unread | the same parse error |
| unary operators per operand | at most one prefix and one postfix | any number: `- - x`, `x!!` |

`buildExpressionParserStrict` follows Text.Parsec.Expr and is the one to use
for new grammars; `buildExpressionParser` keeps its behaviour for existing
callers.

## Parsing a token stream

The same combinators run over any `STREAM`. Lex your input into a token list,
then instantiate `ParsecFn` with `ListStream`:

```sml
infix 1 >>= >>
infix 1 <*
infixr 1 <|>
infix 0 <?>

datatype tok = TNum of int | TPlus | TStar | TLParen | TRParen
fun showTok (TNum n) = Int.toString n
  | showTok TPlus = "+" | showTok TStar = "*"
  | showTok TLParen = "(" | showTok TRParen = ")"

structure TokStream = ListStream (type t = tok val show = showTok)
structure TP = ParsecFn (TokStream)
local open TP in
  val num  = satMap (fn TNum n => SOME n | _ => NONE) <?> "number"
  val plus = sat (fn TPlus => true | _ => false) >> return (op +)
  val star = sat (fn TStar => true | _ => false) >> return (op * )
  val lpar = sat (fn TLParen => true | _ => false)
  val rpar = sat (fn TRParen => true | _ => false)
  fun expr () = chainl1 (delay term) plus
  and term () = chainl1 (delay factor) star
  and factor () = num <|> between lpar rpar (delay expr)
end

(* 2 + 3 * 4 = 14 *)
val TP.Ok n =
  TP.runParser (TP.delay expr)
               (TokStream.fromList [TNum 2, TPlus, TNum 3, TStar, TNum 4])
```

`satMap` reads one token and extracts its payload in one step. Errors from a
token stream have the token index as their position:
`TP.showPos (#pos e) ^ ": " ^ TP.errorMessage e` gives `token 3: expected
number`. `TP.runParserRest` returns the unread tokens along with the value.

## API reference

Generic core (`PARSEC`, the result of `ParsecFn`; all of it is also in
`CharParsec`):

| group | names |
| --- | --- |
| running | `runParser`, `runParserRest` (also returns the input left over) |
| errors | `errorToString`, `errorMessage`, `showPos`, `showItem`, `region`, `observing`, `withRecovery` |
| core | `return`, `fail`, `unexpected`, `>>=`, `>>`, `<*`, `<*>`, `<$>`, `<|>`, `<?>`, `try` |
| named aliases | `andThen`, `seqRight`, `seqLeft`, `ap`, `map`, `orElse`, `label` |
| primitives | `anyItem`, `sat`, `satMap`, `eof`, `getPosition`, `getInput`, `primitive` |
| repetition | `many`, `many1`, `skipMany`, `skipMany1`, `count`, `countRange`, `foldMany`, `manyTill`, `many1Till`, `skipManyTill` |
| separators | `sepBy`, `sepBy1`, `endBy`, `endBy1`, `sepEndBy`, `sepEndBy1`, `between` |
| choice and look-ahead | `optional`, `option`, `choice`, `notFollowedBy`, `lookAhead` |
| chains | `chainl1`, `chainr1`, `chainl`, `chainr` |
| building blocks | `void`, `sequence`, `map2`, `spanned`, `delay`, `fix` |

The combinators added most recently:

| name | type | notes |
| --- | --- | --- |
| `runParserRest` | `'a parser -> stream -> ('a * stream) result` | in `CharParsec` the input is a `string` |
| `unexpected` | `string -> 'a parser` | `fail ("unexpected " ^ what)` |
| `satMap` | `(item -> 'a option) -> 'a parser` | read one item and convert it |
| `getPosition` | `pos parser` | never consumes |
| `getInput` | `stream parser` | the unread input |
| `primitive` | `(stream -> ('a * stream) option) -> 'a parser` | a parser from a function on the stream; consumes when the offset moved |
| `lookAhead` | `'a parser -> 'a parser` | the value without consuming; a failure is passed through |
| `spanned` | `'a parser -> ('a * pos * pos) parser` | value, start and end position |
| `void` | `'a parser -> unit parser` | |
| `sequence` | `'a parser list -> 'a list parser` | |
| `map2` | `('a * 'b -> 'c) -> 'a parser -> 'b parser -> 'c parser` | |
| `foldMany` | `('a * 'b -> 'b) -> 'b -> 'a parser -> 'b parser` | `many` folded as it goes |
| `many1Till` | `'a parser -> 'b parser -> 'a list parser` | `manyTill` with at least one item |
| `skipManyTill` | `'a parser -> 'b parser -> 'b parser` | returns the end parser's value |
| `countRange` | `int * int -> 'a parser -> 'a list parser` | between `lo` and `hi` times |
| `fix` | `('a parser -> 'a parser) -> 'a parser` | recursion in one expression |
| `errorMessage` | `error -> string` | `errorToString` without the location |
| `showPos`, `showItem` | `pos -> string`, `item -> string` | the stream's renderings |
| `region`, `observing`, `withRecovery` | | see [Error messages](#error-messages) |

Character layer (`CharParsec`, signature `CHAR_PARSEC`, which is
`PARSEC_CORE` with `item = char` plus the following):

| group | names |
| --- | --- |
| running | `runParser` and `runParserRest` (from a `string`), `runParserAt` (`pos -> 'a parser -> string -> 'a result`, positions start at `pos`), `parse` (whole input) |
| errors | `errorPretty : { file : string option, source : string } -> error -> string` |
| characters | `anyChar`, `char`, `string`, `stringCI`, `oneOf`, `noneOf`, `digit`, `letter`, `space`, `newline`, `crlf`, `endOfLine`, `tab`, `upper`, `lower`, `alphaNum`, `hexDigit`, `octDigit` |
| scanners | `spaces`, `takeWhile`, `takeWhile1`, `skipWhile` |
| numbers | `integerInf` (arbitrary precision), `integer` (host `int`) |
| lexer kit | `lexeme` (= `token`), `symbol`, `parens`, `brackets`, `braces`, `identifier`, `keyword`, `commaSep`, `commaSep1`, `semiSep`, `semiSep1` |

Other modules:

- Token parser (`TokenParserFn` functor, signature `TOKEN_PARSER`): see
  [Token parser](#token-parser).
- Expression builder (`ExprParserFn` functor; `CharExpr` instance):
  `buildExpressionParser`, `buildExpressionParserStrict`, `assoc`, `operator`
  (`Infix` / `Prefix` / `Postfix`).
- Streams: `CharStream` (`fromString`, `fromStringAt`, `advance`, `remaining`,
  `startPos`), `ListStream` functor (`fromList`, `remaining`).

## Example

`make example` builds and runs [`examples/demo.sml`](examples/demo.sml), which
parses a function-call argument list, evaluates a `let`-bound arithmetic
expression built with the precedence-table expression parser, reports a
malformed-input parse error with its source position (on one line, then drawn
against the source by `errorPretty`), and lexes a declaration with a
`TokenParserFn` instance (output is byte-identical under MLton and Poly/ML):

```
sml-parsec demo
================

call:   sum(...) parsed -> name="sum", args=[1, 2, 3, 42]
let:    total = 11
bad:    parse error at line 1, column 5: expected digit or '('

demo.txt:1:5: expected digit or '('
  1 | 2 + * 3
    |     ^

tokens: msg = "hi\tthere" (8 characters)
```

## Project layout

```
sml.pkg                                         smlpkg manifest
Makefile                                        build + test
lib/github.com/sjqtentacles/sml-parsec/
  stream.sig                                    the STREAM signature
  parsec.sig                                    the generic PARSEC signature (and PARSEC_CORE)
  parsecfn.sml                                  ParsecFn functor (the core)
  charstream.sml                                CharStream : CHAR_STREAM
  charparseccore.sml                            ParsecFn(CharStream) as a named core
  charparsec.sig                                CHAR_PARSEC signature
  charparsec.sml                                CharParsec (chars + lexer kit + runParser)
  expr.sig                                      the EXPR_PARSER signature
  exprfn.sml                                    ExprParserFn functor (precedence tables)
  charexpr.sml                                  CharExpr = ExprParserFn(CharParsecCore)
  tokenparser.sig                               the TOKEN_PARSER signature
  tokenparserfn.sml                             TokenParserFn functor (lexer from a language description)
  tokenstream.sml                               ListStream functor
  parsec.mlb                                    MLB for consumers
test/
  sources.mlb                                   test basis
  harness.sml                                   the shared test harness
  test.sml                                      assertion suite
examples/
  demo.sml                                      the demo run by `make example`
tools/polybuild                                 builds an .mlb with Poly/ML
.github/workflows/ci.yml                        CI (MLton + Poly/ML)
```

## License

MIT. See [LICENSE](LICENSE).

The strict expression builder and the token parser follow Haskell's parsec
(Daan Leijen, Paolo Martini) and keep its BSD-style notice: see
[LICENSE-PARSEC](LICENSE-PARSEC).
