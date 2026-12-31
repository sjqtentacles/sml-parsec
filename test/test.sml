(* Tests for sml-parsec, standardized on the shared sml-test Harness. *)

structure Tests =
struct
  open Harness

(* Consumers must declare infix status for the operator-named values before
 * using them in infix position. These must match the fixities the library
 * uses internally. *)
infix 1 >>= >>
infix 1 <*
infix 4 <*> <$>
infixr 1 <|>
infix 0 <?>

open CharParsec

fun okEq eq (r, expected) =
    case r of Ok v => eq (v, expected) | Err _ => false

fun isErr r = case r of Err _ => true | Ok _ => false

(* error offset, for position assertions *)
fun errOff r = case r of Err e => SOME (#off (#pos e)) | Ok _ => NONE

(* ---- an arithmetic evaluator built from the combinators ---- *)
(* grammar:  expr = term (('+'|'-') term)* ; term = factor (('*'|'/') factor)*
             factor = integer | '(' expr ')'        (all whitespace-tolerant) *)
fun makeExpr () =
    let
      val addop = token ((char #"+" >> return (op +))
                         <|> (char #"-" >> return (op -)))
      val mulop = token ((char #"*" >> return (op * ))
                         <|> (char #"/" >> return (op div)))
      fun expr () = chainl1 (delay term) addop
      and term () = chainl1 (delay factor) mulop
      and factor () =
            token integer
            <|> between (token (char #"(")) (token (char #")")) (delay expr)
    in
      spaces >> (delay expr <* eof)
    end

(* ---- token-stream demo: a separate parser instance over a token list ----
   `item` is a small datatype standing in for a lexer's output. We reuse the
   exact same combinators (delay/chainl1/between/...) that the char parser uses,
   proving the core is genuinely stream-agnostic. *)
datatype tok = TNum of int | TPlus | TStar | TLParen | TRParen

fun showTok t =
    case t of
        TNum n => Int.toString n
      | TPlus => "+"
      | TStar => "*"
      | TLParen => "("
      | TRParen => ")"

structure TokStream = ListStream (type t = tok val show = showTok)
structure TP = ParsecFn (TokStream)

fun runTokenTests () =
  let
    local
      infix 1 >>= >>
      infix 1 <*
      infix 4 <*> <$>
      infixr 1 <|>
      infix 0 <?>
    in
      open TP
      (* a number token, extracting its int payload *)
      val num = sat (fn TNum _ => true | _ => false)
                >>= (fn TNum n => return n | _ => fail "number")
      val plus = sat (fn TPlus => true | _ => false) >> return (op +)
      val star = sat (fn TStar => true | _ => false) >> return (op * )
      val lpar = sat (fn TLParen => true | _ => false)
      val rpar = sat (fn TRParen => true | _ => false)
      fun expr () = chainl1 (delay term) plus
      and term () = chainl1 (delay factor) star
      and factor () = num <|> between lpar rpar (delay expr)
      val top = delay expr <* eof
      fun runToks ts = TP.runParser top { toks = ts, idx = 0 }
    end
    (* 2 + 3 * 4 = 14 *)
    val () = check "token stream: 2 + 3 * 4 = 14"
                   (case runToks [TNum 2, TPlus, TNum 3, TStar, TNum 4] of
                        TP.Ok n => n = 14 | TP.Err _ => false)
    (* (2 + 3) * 4 = 20 *)
    val () = check "token stream: (2 + 3) * 4 = 20"
                   (case runToks [TLParen, TNum 2, TPlus, TNum 3, TRParen,
                                  TStar, TNum 4] of
                        TP.Ok n => n = 20 | TP.Err _ => false)
    (* a malformed token stream fails *)
    val () = check "token stream: rejects trailing token"
                   (case runToks [TNum 1, TNum 2] of
                        TP.Err _ => true | TP.Ok _ => false)
    (* error position is reported as a token offset *)
    val () = check "token stream: error at token offset 2"
                   (case runToks [TNum 1, TStar, TStar] of
                        TP.Err e => #off (#pos e) = 2 | TP.Ok _ => false)
    (* new combinators are stream-generic: choice + chainr1 over tokens.
       Build a right-associative '+' fold to contrast with the left-assoc expr
       grammar above, and use choice to pick a number-or-paren atom. *)
    val () =
      let
        local
          infix 1 >>= >>
          infix 1 <*
          infixr 1 <|>
        in
          open TP
          val num2 = sat (fn TNum _ => true | _ => false)
                     >>= (fn TNum n => return n | _ => fail "number")
          val lpar2 = sat (fn TLParen => true | _ => false)
          val rpar2 = sat (fn TRParen => true | _ => false)
          (* choice over a singleton + paren atom *)
          fun atom () = choice [num2, between lpar2 rpar2 (delay rexpr)]
          (* right-associative subtraction via chainr1: 10-(3-2) style.
             We reuse TPlus as the operator token but fold right. *)
          and rexpr () =
            chainr1 (delay atom)
                    (sat (fn TPlus => true | _ => false) >> return (op -))
          val rtop = delay rexpr <* eof
          fun runR ts = TP.runParser rtop { toks = ts, idx = 0 }
        end
        (* 10 - 3 - 2 folded RIGHT = 10 - (3 - 2) = 9 *)
        val () = check "token stream: chainr1 right-assoc (10-3-2 = 9)"
                       (case runR [TNum 10, TPlus, TNum 3, TPlus, TNum 2] of
                            TP.Ok n => n = 9 | TP.Err _ => false)
        (* choice falls through to the paren atom *)
        val () = check "token stream: choice picks paren atom"
                       (case runR [TLParen, TNum 7, TRParen] of
                            TP.Ok n => n = 7 | TP.Err _ => false)
      in () end
  in () end

(* ---- new combinator vocabulary tests ----
   Exercises choice, chainr1, chainl/chainr, count, manyTill, notFollowedBy,
   endBy/sepEndBy, skipMany/skipMany1, and option. All built on the generic
   core, so they are available through CharParsec. *)
fun runCombinatorTests () =
  let
    (* choice: first matching alternative wins *)
    val abc = choice [char #"a", char #"b", char #"c"]
    val () = check "choice picks a match"
                   (okEq (op = : char*char->bool) (runParser abc "b", #"b"))
    val () = check "choice fails when none match" (isErr (runParser abc "z"))

    (* chainr1: right-associative exponentiation 2^3^2 = 2^(3^2) = 512 *)
    val powop = token (char #"^") >> return (fn (a, b) => Int.toString
                  (Real.round (Math.pow (real (valOf (Int.fromString a)),
                                         real (valOf (Int.fromString b))))))
    val powexpr = spaces >> (chainr1 (token (implode <$> many1 digit)) powop <* eof)
    val () = check "chainr1 is right-associative (2^3^2 = 512)"
                   (okEq (op = : string*string->bool) (runParser powexpr "2^3^2", "512"))

    (* chainl/chainr: zero-or-more chaining with a default *)
    val sumc = chainl (token integer) (token (char #"+") >> return (op +)) 0
    val () = check "chainl folds left with default"
                   (okEq (op =) (runParser (spaces >> (sumc <* eof)) "1+2+3", 6))
    val () = check "chainl returns default on empty"
                   (okEq (op =) (runParser (spaces >> (sumc <* eof)) "", 0))
    val subr = chainr (token integer) (token (char #"-") >> return (op -)) 0
    val () = check "chainr folds right (1-2-3 = 2)"
                   (okEq (op =) (runParser (spaces >> (subr <* eof)) "1-2-3", 2))

    (* count: exactly n *)
    val () = check "count parses exactly 3"
                   (okEq (op =) (runParser (implode <$> count 3 digit) "12345", "123"))
    val () = check "count fails when too few" (isErr (runParser (count 3 digit) "12"))

    (* manyTill: a line comment "//...\n" *)
    val comment = string "//" >> manyTill anyChar (char #"\n")
    val () = check "manyTill stops at terminator"
                   (okEq (op =) (runParser (implode <$> comment) "//hi\nrest", "hi"))

    (* notFollowedBy: never consumes; succeeds when p fails *)
    val () = check "notFollowedBy succeeds when p absent"
                   (okEq (op = : unit*unit->bool)
                         (runParser (notFollowedBy digit) "abc", ()))
    val () = check "notFollowedBy fails when p present"
                   (isErr (runParser (notFollowedBy digit) "1bc"))
    (* must not consume: digit still matches after notFollowedBy letter *)
    val () = check "notFollowedBy does not consume"
                   (okEq (op = : char*char->bool)
                         (runParser (notFollowedBy letter >> digit) "1", #"1"))

    (* endBy / sepEndBy: semicolon-terminated items *)
    val ints = endBy (token integer) (token (char #";"))
    val () = check "endBy requires trailing separator"
                   (okEq (op = : int list*int list->bool)
                         (runParser (spaces >> (ints <* eof)) "1;2;3;", [1,2,3]))
    val intsE = sepEndBy (token integer) (token (char #";"))
    val () = check "sepEndBy allows optional trailing separator"
                   (okEq (op =) (runParser (spaces >> (intsE <* eof)) "1;2;3", [1,2,3]))
    val () = check "sepEndBy with trailing separator"
                   (okEq (op =) (runParser (spaces >> (intsE <* eof)) "1;2;3;", [1,2,3]))

    (* skipMany / skipMany1 *)
    val () = check "skipMany consumes zero or more"
                   (okEq (op = : char*char->bool)
                         (runParser (skipMany (char #" ") >> char #"x") "   x", #"x"))
    val () = check "skipMany1 requires at least one"
                   (isErr (runParser (skipMany1 (char #" ") >> char #"x") "x"))

    (* option: default when p does not match *)
    val () = check "option supplies default"
                   (okEq (op =) (runParser (option 99 integer) "abc", 99))
    val () = check "option uses parsed value"
                   (okEq (op =) (runParser (option 99 integer) "7", 7))

    (* choice reports what its alternatives expected *)
    fun errStr r = case r of Err e => errorToString e | Ok _ => "Ok"
    val () = checkString "choice error lists every alternative"
                   ("parse error at line 1, column 1: expected 'a' or 'b' or 'c'",
                    errStr (runParser abc "z"))
    val () = checkString "choice of one keeps its label"
                   ("parse error at line 1, column 1: expected digit",
                    errStr (runParser (choice [digit]) "z"))
    val () = checkString "choice keeps an explicit fail message"
                   ("parse error at line 1, column 1: boom",
                    errStr (runParser (choice [char #"a", fail "boom"]) "z"))
    val () = checkString "choice of nothing fails"
                   ("parse error at line 1, column 1: no alternative matched",
                    errStr (runParser (choice [] : char parser) "z"))

    (* merged errors list each label once, in first-seen order *)
    val () = checkString "duplicate expected labels are merged"
                   ("parse error at line 1, column 1: expected digit",
                    errStr (runParser ((digit >> char #"a") <|> (digit >> char #"b")) "x"))
    val () = checkString "label order is kept when merging"
                   ("parse error at line 1, column 1: expected letter or digit or 'x'",
                    errStr (runParser (choice [letter, digit, letter, char #"x", digit]) "?"))

    (* iterations that consume nothing end the repetition *)
    val word = implode <$> many letter
    val cat = spaces >> return (op ^)
    val () = checkString "manyTill: empty item, no terminator -> end's error"
                   ("parse error at line 1, column 1: expected ';'",
                    errStr (runParser (manyTill (many digit) (char #";")) "abc"))
    val () = checkString "manyTill: empty item after progress -> end's error"
                   ("parse error at line 1, column 3: expected ';'",
                    errStr (runParser (manyTill (many digit) (char #";")) "12abc"))
    val () = check "manyTill: failure after progress stays committed"
                   (isErr (runParser (manyTill (many digit) (char #";") <|> return [])
                                     "12abc"))
    val () = check "manyTill: possibly-empty item still reaches terminator"
                   (okEq (op =) (runParser (List.map implode <$> manyTill (many digit) (char #";"))
                                           "12;", ["12"]))
    val () = checkStringList "sepEndBy: empty item and separator"
                   ([""], case runParser (sepEndBy word spaces) "1" of
                              Ok ws => ws | Err _ => ["Err"])
    val () = checkStringList "sepEndBy: stops after the last real item"
                   (["ab", "cd"], case runParser (sepEndBy word spaces) "ab cd1" of
                                      Ok ws => ws | Err _ => ["Err"])
    val () = checkStringList "sepEndBy: empty items between real separators"
                   (["a", "", "b", ""],
                    case runParser (sepEndBy word (char #",")) "a,,b," of
                        Ok ws => ws | Err _ => ["Err"])
    val () = check "chainl1: empty term and operator"
                   (okEq (op =) (runParser (chainl1 word cat) "1", ""))
    val () = check "chainl1: stops after the last real term"
                   (okEq (op =) (runParser (chainl1 word cat) "ab cd1", "abcd"))
    val () = check "chainr1: empty term and operator"
                   (okEq (op =) (runParser (chainr1 word cat) "1", ""))
    val () = check "chainr1: stops after the last real term"
                   (okEq (op =) (runParser (chainr1 word cat) "ab cd1", "abcd"))
  in () end

(* ---- zero-fixity ergonomics: a grammar written with ONLY named aliases ----
   No `infix` declarations are in scope inside this function; every combinator
   is the curried, prefix-named form (andThen/seqRight/seqLeft/ap/map/orElse/
   label). Proves a consumer can avoid fixity declarations entirely. *)
fun runAliasTests () =
  let
    (* a signed integer, then end-of-input, all without operators *)
    val signedInt =
        orElse (seqRight (char #"~") (map (fn n => ~n) integer))
               integer
    val full = seqLeft (seqRight spaces signedInt) eof
    val () = check "alias: map negates"
                   (okEq (op =) (runParser full "~5", ~5))
    val () = check "alias: orElse falls through"
                   (okEq (op =) (runParser full "5", 5))

    (* andThen (bind) + return-style via map *)
    val twoDigits =
        andThen digit (fn a =>
          andThen digit (fn b =>
            return (Char.ord a * 100 + Char.ord b)))
    val () = check "alias: andThen sequences"
                   (okEq (op =) (runParser twoDigits "12",
                                 Char.ord #"1" * 100 + Char.ord #"2"))

    (* ap: applicative application, building a pair *)
    val pairP =
        ap (map (fn a => fn b => (a, b)) letter) letter
    val () = check "alias: ap applies"
                   (okEq (fn ((a,b),(c,d)) => a=c andalso b=d)
                         (runParser pairP "xy", (#"x", #"y")))

    (* label: override the expected set, prefix form *)
    val labeled = label digit "a number"
    val () = check "alias: label sets expected"
                   (case runParser labeled "q" of
                        Err e => List.exists (fn s => s = "a number") (#expected e)
                      | Ok _ => false)
  in () end

(* ---- lexer / token kit + parse driver tests ---- *)
fun runLexerTests () =
  let
    (* symbol: matches the literal and eats trailing whitespace *)
    val () = check "symbol matches and skips trailing space"
                   (okEq (op = : string*string->bool)
                         (runParser (symbol "let" >> symbol "x") "let   x  ", "x"))

    (* parens around an integer *)
    val () = check "parens wraps a parser"
                   (okEq (op =) (runParser (parens (token integer)) "( 42 )", 42))
    val () = check "brackets wraps a parser"
                   (okEq (op =) (runParser (brackets (token integer)) "[7]", 7))

    (* identifier: first alpha, rest alnum *)
    val ident = identifier Char.isAlpha Char.isAlphaNum
    val () = check "identifier parses alnum word"
                   (okEq (op =) (runParser ident "foo123 bar", "foo123"))
    val () = check "identifier rejects leading digit" (isErr (runParser ident "1foo"))

    (* keyword: a symbol not followed by an identifier char *)
    val () = check "keyword 'let' matches"
                   (okEq (op = : unit*unit->bool) (runParser (keyword "let") "let ", ()))
    val () = check "keyword 'let' rejects 'lettuce'"
                   (isErr (runParser (keyword "let") "lettuce"))

    (* commaSep *)
    val () = check "commaSep parses list"
                   (okEq (op = : int list*int list->bool)
                         (runParser (commaSep (token integer)) "1, 2, 3", [1,2,3]))
    val () = check "commaSep parses empty"
                   (okEq (op =) (runParser (commaSep (token integer)) "", []))

    (* parse driver: requires full input (unlike runParser) *)
    val () = check "parse consumes leading space and requires eof"
                   (okEq (op =) (parse integer "  42", 42))
    val () = check "parse rejects trailing input that runParser allows"
                   (isErr (parse integer "42 rest"))
    val () = check "runParser still allows trailing input"
                   (okEq (op =) (runParser integer "42rest", 42))

    (* lexeme is the new name for token; token kept as alias *)
    val () = check "lexeme behaves like token"
                   (okEq (op =) (runParser (lexeme integer >> lexeme integer) "1 2", 2))
  in () end

(* ---- buildExpressionParser tests ----
   Re-derive the arithmetic evaluator from a precedence table and check it
   matches the hand-rolled makeExpr, then add a right-associative power operator
   and a prefix negation. CharExpr.parser unifies with CharParsec.parser. *)
fun runExprTests () =
  let
    open CharExpr  (* assoc + operator constructors + buildExpressionParser *)
    (* factor: an integer or a parenthesised expression. Tie the knot with
       delay since exprP is recursive through the table. *)
    fun mulop () = lexeme (char #"*") >> return (op * )
    fun divop () = lexeme (char #"/") >> return (op div)
    fun addop () = lexeme (char #"+") >> return (op +)
    fun subop () = lexeme (char #"-") >> return (op -)
    fun table () =
        [ [ Infix (mulop (), LeftAssoc), Infix (divop (), LeftAssoc) ],
          [ Infix (addop (), LeftAssoc), Infix (subop (), LeftAssoc) ] ]
    fun factor () =
        lexeme integer
        <|> parens (delay exprP)
    and exprP () = buildExpressionParser (table ()) (delay factor)
    val full = spaces >> (delay exprP <* eof)
    fun evalE s = runParser full s

    val () = check "expr builder: 2+3*4 = 14" (okEq (op =) (evalE "2+3*4", 14))
    val () = check "expr builder: (2+3)*4 = 20" (okEq (op =) (evalE "(2+3)*4", 20))
    val () = check "expr builder: left-assoc 10-3-2 = 5" (okEq (op =) (evalE "10-3-2", 5))
    val () = check "expr builder: 8/2/2 = 2" (okEq (op =) (evalE "8/2/2", 2))
    (* match the hand-rolled evaluator on the existing sample batch *)
    val cases = [("7", 7), ("1+1", 2), ("100", 100), ("2*3+4*5", 26),
                 ("((1))", 1), ("8/2/2", 2), ("1+2+3+4+5", 15)]
    val () = check "expr builder: matches makeExpr on sample batch"
                   (List.all (fn (s, v) => okEq (op =) (evalE s, v)) cases)

    (* right-associative power: 2^3^2 = 2^(3^2) = 512 *)
    fun powop () = lexeme (char #"^") >> return (fn (a, b) =>
                     Real.round (Math.pow (real a, real b)))
    fun ptable () = [ [ Infix (powop (), RightAssoc) ] ]
    fun pfactor () = lexeme integer <|> parens (delay ppow)
    and ppow () = buildExpressionParser (ptable ()) (delay pfactor)
    val () = check "expr builder: right-assoc 2^3^2 = 512"
                   (okEq (op =) (runParser (spaces >> (delay ppow <* eof)) "2^3^2", 512))

    (* prefix negation: -5, and -(-5) written --5 *)
    fun negop () = lexeme (char #"-") >> return (fn x => ~x)
    fun ntable () = [ [ Prefix (negop ()) ] ]
    fun nfactor () = lexeme integer <|> parens (delay nexpr)
    and nexpr () = buildExpressionParser (ntable ()) (delay nfactor)
    val () = check "expr builder: prefix negation -5 = ~5"
                   (okEq (op =) (runParser (spaces >> (delay nexpr <* eof)) "-5", ~5))
    (* one prefix operator only: the second minus is the sign `integer` reads
       itself (see "- - 5" in the strict-builder tests for real chaining) *)
    val () = check "expr builder: prefix minus on a signed literal --5 = 5"
                   (okEq (op =) (runParser (spaces >> (delay nexpr <* eof)) "--5", 5))
  in () end

(* ---- numeric-boundary tests: overflow safety + cross-compiler determinism ----
   The old `integer` did `valOf (Int.fromString ...)`, which on a huge literal
   raised an uncaught Overflow under MLton (fixed-width int) while Poly/ML
   (arbitrary-precision int) silently succeeded -- breaking both the `result`
   contract and the ecosystem's "deterministic across MLton and Poly/ML"
   guarantee. `integer` must now always return a *result* (never raise);
   `integerInf` must parse arbitrary-precision integers losslessly and
   identically on both compilers. *)
fun runNumericTests () =
  let
    val () = section "numeric boundaries"
    val big63 = "9223372036854775808"  (* 2^63: overflows a signed 64-bit int *)
    val big40 = "1234567890123456789012345678901234567890"
    fun noRaise th = (ignore (th ()); true) handle _ => false

    (* `integer` must not crash on out-of-range input: it yields Ok or Err. *)
    val () = check "integer: 2^63 returns a result, never raises"
                   (noRaise (fn () => case runParser integer big63 of
                                          Ok _ => () | Err _ => ()))
    val () = check "integer: 40-digit returns a result, never raises"
                   (noRaise (fn () => case runParser integer big40 of
                                          Ok _ => () | Err _ => ()))
    (* normal-range integers still parse to the expected int. *)
    val () = check "integer: 42" (okEq (op =) (runParser integer "42", 42))
    val () = check "integer: ~7" (okEq (op =) (runParser integer "-7", ~7))

    (* integerInf: arbitrary precision, lossless and identical on both compilers. *)
    val () = check "integerInf: 2^63 parses losslessly"
                   (okEq (op =) (runParser integerInf big63,
                                 valOf (IntInf.fromString big63)))
    val () = check "integerInf: 40-digit parses losslessly"
                   (okEq (op =) (runParser integerInf big40,
                                 valOf (IntInf.fromString big40)))
    val () = check "integerInf: negative"
                   (okEq (op =) (runParser integerInf "-42", ~42 : IntInf.int))
    val () = check "integerInf: rejects non-digit" (isErr (runParser integerInf "x"))
  in () end

(* ======================================================================
   Tests added with the second feature round. Everything below checks either
   an export the suite above never called, or one that is new.
   ====================================================================== *)

fun errStr r = case r of Err e => errorToString e | Ok _ => "Ok"
fun showWith f r = case r of Ok v => "Ok " ^ f v | Err e => errorToString e
fun showChar c = String.str c
fun showUnit () = "()"
fun showInts ns = "[" ^ String.concatWith "," (List.map Int.toString ns) ^ "]"
fun showStrs ss = "[" ^ String.concatWith "," ss ^ "]"
fun showPosn ({ line, col, off } : pos) =
    Int.toString line ^ ":" ^ Int.toString col ^ "@" ^ Int.toString off

(* How a parser ended on an input: did it succeed, and did it consume?
   Consumption is not visible in a `result`, so it is probed through `<|>`,
   which takes its right-hand side only after a non-consuming failure. *)
fun kind p s =
    let
      val ok = case runParser p s of Ok _ => true | Err _ => false
      val probe =
          if ok then (void p >> fail "probe") <|> return ()
          else void p <|> return ()
      val empty = case runParser probe s of Ok _ => true | Err _ => false
    in
      (if ok then "ok" else "err") ^ "/" ^ (if empty then "empty" else "consumed")
    end

(* run each (name, expected, actual) row as one string check *)
fun rows xs = List.app (fn (name, expected, actual) =>
                           checkString name (expected, actual)) xs

val digitVal = (fn c => Char.ord c - 48) <$> digit
val plus = char #"+" >> return (op + : int * int -> int)
fun at (l, c) = "parse error at line " ^ Int.toString l ^ ", column "
                ^ Int.toString c ^ ": "

(* ---- errorToString: exact text ---- *)
fun runErrorTextTests () =
  let
    val () = section "error messages"
    val big40 = "1234567890123456789012345678901234567890"
  in
    rows
    [ ("char mismatch", at (1, 1) ^ "expected 'x'",
       errStr (runParser (char #"x") "y")),
      ("char at end of input", at (1, 1) ^ "expected 'x'",
       errStr (runParser (char #"x") "")),
      ("string mismatch is reported where it diverges",
       at (1, 3) ^ "expected \"abc\"", errStr (runParser (string "abc") "abd")),
      ("string cut short by end of input",
       at (1, 3) ^ "expected \"abc\"", errStr (runParser (string "abc") "ab")),
      ("digit", at (1, 1) ^ "expected digit", errStr (runParser digit "x")),
      ("letter", at (1, 1) ^ "expected letter", errStr (runParser letter "1")),
      ("sat has no label", at (1, 1) ^ "unexpected input",
       errStr (runParser (sat Char.isUpper) "z")),
      ("oneOf has no label", at (1, 1) ^ "unexpected input",
       errStr (runParser (oneOf "abc") "z")),
      ("oneOf at end of input", at (1, 1) ^ "expected more input",
       errStr (runParser (oneOf "abc") "")),
      ("noneOf has no label", at (1, 1) ^ "unexpected input",
       errStr (runParser (noneOf "abc") "a")),
      ("anyChar at end of input", at (1, 1) ^ "expected any item",
       errStr (runParser anyChar "")),
      ("eof with input left", at (1, 1) ^ "expected end of input",
       errStr (runParser eof "x")),
      ("fail", at (1, 1) ^ "boom", errStr (runParser (fail "boom" : char parser) "x")),
      ("unexpected", at (1, 1) ^ "unexpected comma",
       errStr (runParser (unexpected "comma" : char parser) ",")),
      ("many1 on no match", at (1, 1) ^ "expected digit", errStr (runParser (many1 digit) "abc")),
      ("line and column after newlines", at (3, 3) ^ "expected digit",
       errStr (runParser (spaces >> digit) "\n\n  x")),
      ("column restarts after a newline", at (2, 1) ^ "expected 'c'",
       errStr (runParser (string "ab" >> char #"\n" >> char #"c") "ab\nd")),
      ("a tab is one column", at (1, 2) ^ "expected digit",
       errStr (runParser (char #"\t" >> digit) "\tx")),
      ("integer needs a digit", at (1, 1) ^ "expected digit",
       errStr (runParser integer "x")),
      ("integer after its sign", at (1, 2) ^ "expected digit",
       errStr (runParser integer "-")),
      ("integer too large for any int",
       at (1, 41) ^ "integer literal out of range for this compiler's int",
       errStr (runParser integer big40)),
      ("parse requires end of input (trailing space is not skipped)",
       at (1, 3) ^ "expected end of input",
       errStr (parse integer "42 rest")),
      ("notFollowedBy", at (1, 1) ^ "unexpected input",
       errStr (runParser (notFollowedBy digit) "1")),
      ("keyword followed by a letter", at (1, 4) ^ "unexpected input",
       errStr (runParser (keyword "let") "lettuce")),
      ("label replaces the expected set", at (1, 1) ^ "expected a number",
       errStr (runParser (digit <?> "a number") "x")),
      ("alternatives merge", at (1, 1) ^ "expected digit or letter",
       errStr (runParser (digit <|> letter) "?")),
      ("the alternative that got furthest wins", at (1, 3) ^ "expected 'c'",
       errStr (runParser (try (char #"a" >> char #"b" >> char #"c")
                          <|> try (char #"a" >> char #"x")) "abd")),
      ("sepBy1 after a separator", at (1, 3) ^ "expected digit",
       errStr (runParser (sepBy1 digit (char #",")) "1,x")),
      ("count with too few", at (1, 3) ^ "expected digit",
       errStr (runParser (count 3 digit) "12")),
      ("between: wrong close", at (1, 3) ^ "expected ')'",
       errStr (runParser (between (char #"(") (char #")") digit) "(1]")),
      ("manyTill runs out of input", at (1, 4) ^ "expected any item",
       errStr (runParser (manyTill anyChar (char #";")) "abc")),
      ("chainl1 missing operand", at (1, 3) ^ "expected digit",
       errStr (runParser (chainl1 integer plus) "1+")),
      ("skipMany1 on no match", at (1, 1) ^ "expected ' '",
       errStr (runParser (skipMany1 (char #" ")) "x")),
      ("endBy1 missing separator", at (1, 2) ^ "expected ';'",
       errStr (runParser (endBy1 digit (char #";")) "1")),
      ("symbol mismatch", at (1, 3) ^ "expected \"let\"",
       errStr (runParser (symbol "let") "lex")),
      ("parens missing close", at (1, 3) ^ "expected ')'",
       errStr (runParser (parens integer) "(1")),
      ("identifier starting with a digit", at (1, 1) ^ "unexpected input",
       errStr (runParser (identifier Char.isAlpha Char.isAlphaNum) "1")),
      ("commaSep1 on nothing", at (1, 1) ^ "expected digit",
       errStr (runParser (commaSep1 integer) "")),
      ("errorMessage is the text after the location", "expected digit or letter",
       case runParser (digit <|> letter) "?" of
           Err e => errorMessage e | Ok _ => "Ok"),
      ("showPos renders line and column",
       "line 3, column 3",
       case runParser (spaces >> digit) "\n\n  x" of
           Err e => showPos (#pos e) | Ok _ => "Ok"),
      ("showItem quotes a character", "'x'", showItem #"x") ]
  end

(* ---- exports the suite never called ---- *)
fun runUncoveredTests () =
  let
    val () = section "previously untested exports"
    val ints = showWith showInts
    val () = rows
      [ ("oneOf accepts a member", "Ok b",
         showWith showChar (runParser (oneOf "abc") "b")),
        ("oneOf of the empty set never matches", at (1, 1) ^ "unexpected input",
         showWith showChar (runParser (oneOf "") "a")),
        ("noneOf accepts a non-member", "Ok z",
         showWith showChar (runParser (noneOf "abc") "z")),
        ("noneOf of the empty set matches anything", "Ok a",
         showWith showChar (runParser (noneOf "") "a")),
        ("noneOf at end of input", at (1, 1) ^ "expected more input",
         showWith showChar (runParser (noneOf "abc") "")),
        ("anyItem reads one item", "Ok q",
         showWith showChar (runParser anyItem "q")),
        ("anyChar reads a newline too", "Ok \n",
         showWith showChar (runParser anyChar "\n")),
        ("optional present", "Ok SOME 7",
         showWith (fn SOME n => "SOME " ^ Int.toString n | NONE => "NONE")
                  (runParser (optional digitVal) "7")),
        ("optional absent", "Ok NONE",
         showWith (fn SOME n => "SOME " ^ Int.toString n | NONE => "NONE")
                  (runParser (optional digitVal) "x")),
        ("optional does not hide a consumed failure", at (1, 2) ^ "expected 'b'",
         showWith (fn _ => "?")
                  (runParser (optional (char #"a" >> char #"b")) "ax")),
        ("sepBy1 one item", "Ok [1]", ints (runParser (sepBy1 digitVal (char #",")) "1")),
        ("sepBy1 several", "Ok [1,2,3]",
         ints (runParser (sepBy1 digitVal (char #",")) "1,2,3")),
        ("sepBy1 needs one item", at (1, 1) ^ "expected digit",
         ints (runParser (sepBy1 digitVal (char #",")) "")),
        ("endBy1 several", "Ok [1,2]",
         ints (runParser (endBy1 digitVal (char #";")) "1;2;")),
        ("endBy1 needs one item", at (1, 1) ^ "expected digit",
         ints (runParser (endBy1 digitVal (char #";")) "")),
        ("endBy on nothing", "Ok []", ints (runParser (endBy digitVal (char #";")) "")),
        ("sepEndBy1 without trailing separator", "Ok [1,2]",
         ints (runParser (sepEndBy1 digitVal (char #";")) "1;2")),
        ("sepEndBy1 with trailing separator", "Ok [1,2]",
         ints (runParser (sepEndBy1 digitVal (char #";") <* eof) "1;2;")),
        ("sepEndBy1 needs one item", at (1, 1) ^ "expected digit",
         ints (runParser (sepEndBy1 digitVal (char #";")) ";")),
        ("sepEndBy on nothing", "Ok []",
         ints (runParser (sepEndBy digitVal (char #";")) "")),
        ("commaSep1 skips space after commas", "Ok [1,2,3]",
         ints (runParser (commaSep1 (lexeme integer)) "1 , 2,3")),
        ("semiSep", "Ok [1,2]", ints (runParser (semiSep (lexeme integer)) "1; 2")),
        ("semiSep on nothing", "Ok []", ints (runParser (semiSep (lexeme integer)) "")),
        ("semiSep1", "Ok [4]", ints (runParser (semiSep1 (lexeme integer)) "4")),
        ("semiSep1 needs one item", at (1, 1) ^ "expected digit",
         ints (runParser (semiSep1 (lexeme integer)) "")),
        ("braces", "Ok 5",
         showWith Int.toString (runParser (braces (lexeme integer)) "{ 5 }")),
        ("braces missing close", at (1, 3) ^ "expected '}'",
         showWith Int.toString (runParser (braces (lexeme integer)) "{5")),
        ("count 0 reads nothing", "Ok []", ints (runParser (count 0 digitVal) "12")),
        ("count of a negative number reads nothing", "Ok []",
         ints (runParser (count ~3 digitVal) "12")),
        ("many1 several", "Ok [1,2]", ints (runParser (many1 digitVal) "12x")),
        ("option keeps a consumed failure", at (1, 2) ^ "expected 'b'",
         showWith showChar (runParser (option #"z" (char #"a" >> char #"b")) "ax")) ]

    (* Postfix and NonAssoc in the expression builder *)
    val () =
      let
        open CharExpr
        val double = lexeme (char #"!") >> return (fn x => x * 2)
        val less = lexeme (char #"<") >> return (fn (a, b) => if a < b then 1 else 0)
        val add = lexeme (char #"+") >> return (op + : int * int -> int)
        val e = buildExpressionParser
                  [ [ Postfix double ], [ Infix (add, LeftAssoc) ],
                    [ Infix (less, NonAssoc) ] ]
                  (lexeme integer)
        val show = showWith Int.toString
      in
        rows
        [ ("Postfix applies to its operand", "Ok 6", show (parse e "3!")),
          ("Postfix binds tighter than a later group", "Ok 7", show (parse e "1 + 3!")),
          ("Postfix is optional", "Ok 3", show (parse e "3")),
          ("a second postfix operator is not read", at (1, 3) ^ "expected end of input",
           show (parse e "3!!")),
          ("NonAssoc compares once", "Ok 1", show (parse e "1 < 2")),
          ("NonAssoc sits below the earlier group", "Ok 0", show (parse e "2 + 2 < 3")),
          ("NonAssoc does not chain: the rest is left unread", "Ok 1",
           show (runParser e "1 < 2 < 3")),
          ("NonAssoc does not chain: a full parse fails there",
           at (1, 7) ^ "expected end of input", show (parse e "1 < 2 < 3")) ]
      end

    (* integer at the 32-bit boundaries: in range for both compilers *)
    val () = check "integer: 2147483647 is Ok"
               (case runParser integer "2147483647" of
                    Ok n => IntInf.fromInt n = 2147483647 | Err _ => false)
    val () = check "integer: -2147483648 is Ok"
               (case runParser integer "-2147483648" of
                    Ok n => IntInf.fromInt n = ~2147483648 | Err _ => false)
    val () = check "integer: ~2147483648 is Ok"
               (case runParser integer "~2147483648" of
                    Ok n => IntInf.fromInt n = ~2147483648 | Err _ => false)
    val () = check "integer: leading zeros"
               (okEq (op =) (runParser integer "000123", 123))
    val () = check "integerInf: -0 is 0"
               (okEq (op =) (runParser integerInf "-0", 0 : IntInf.int))
  in () end

(* ---- consumed / empty for every combinator ---- *)
fun runConsumptionTests () =
  let
    val () = section "consumed or empty"
    val a = char #"a" and b = char #"b"
    val ab = a >> b
    fun row (name, expected, actual) =
        checkString (name ^ " -> " ^ expected) (expected, actual)
  in
    List.app row
    [ ("return", "ok/empty", kind (return 1) "a"),
      ("fail", "err/empty", kind (fail "x" : int parser) "a"),
      ("unexpected", "err/empty", kind (unexpected "x" : int parser) "a"),
      ("anyItem", "ok/consumed", kind anyItem "a"),
      ("anyItem at end", "err/empty", kind anyItem ""),
      ("sat match", "ok/consumed", kind (sat Char.isAlpha) "a"),
      ("sat mismatch", "err/empty", kind (sat Char.isAlpha) "1"),
      ("satMap match", "ok/consumed", kind (satMap SOME) "a"),
      ("satMap mismatch", "err/empty", kind (satMap (fn _ => NONE : int option)) "a"),
      ("eof at end", "ok/empty", kind eof ""),
      ("eof with input", "err/empty", kind eof "a"),
      ("bind: second fails after first consumed", "err/consumed", kind ab "ax"),
      ("bind: first fails", "err/empty", kind ab "xb"),
      ("bind: both match", "ok/consumed", kind ab "ab"),
      ("bind: empty then consuming", "ok/consumed", kind (return 1 >> a) "a"),
      ("bind: empty then empty", "ok/empty", kind (return 1 >> return 2) "a"),
      ("<|>: left consumed and failed", "err/consumed", kind (ab <|> a) "ax"),
      ("<|>: left failed empty, right matches", "ok/consumed", kind (b <|> a) "a"),
      ("<|>: both fail empty", "err/empty", kind (a <|> b) "x"),
      ("<|>: right is return", "ok/empty", kind (a <|> return #"z") "x"),
      ("try: consumed failure becomes empty", "err/empty", kind (try ab) "ax"),
      ("try: success stays consumed", "ok/consumed", kind (try ab) "ab"),
      ("<?>: keeps a consumed failure", "err/consumed", kind (ab <?> "ab") "ax"),
      ("<?>: empty failure", "err/empty", kind (a <?> "a") "x"),
      ("many: none", "ok/empty", kind (many a) "x"),
      ("many: some", "ok/consumed", kind (many a) "aax"),
      ("many: item fails after consuming", "err/consumed", kind (many ab) "abax"),
      ("many1: none", "err/empty", kind (many1 a) "x"),
      ("many1: some", "ok/consumed", kind (many1 a) "a"),
      ("skipMany: none", "ok/empty", kind (skipMany a) "x"),
      ("skipMany1: none", "err/empty", kind (skipMany1 a) "x"),
      ("optional: absent", "ok/empty", kind (optional a) "x"),
      ("optional: present", "ok/consumed", kind (optional a) "a"),
      ("optional: consumed failure", "err/consumed", kind (optional ab) "ax"),
      ("option: absent", "ok/empty", kind (option #"z" a) "x"),
      ("choice: none match", "err/empty", kind (choice [a, b]) "x"),
      ("choice: empty list", "err/empty", kind (choice [] : char parser) "x"),
      ("count 0", "ok/empty", kind (count 0 a) "a"),
      ("count: too few", "err/consumed", kind (count 2 a) "ax"),
      ("count: none", "err/empty", kind (count 2 a) "x"),
      ("manyTill: end at once", "ok/consumed", kind (manyTill a b) "b"),
      ("manyTill: empty end at once", "ok/empty", kind (manyTill a eof) ""),
      ("manyTill: neither matches", "err/empty", kind (manyTill a b) "x"),
      ("manyTill: fails after items", "err/consumed", kind (manyTill a b) "aax"),
      ("notFollowedBy: p matches", "err/empty", kind (notFollowedBy ab) "ab"),
      ("notFollowedBy: p fails after consuming", "ok/empty", kind (notFollowedBy ab) "ax"),
      ("sepBy: none", "ok/empty", kind (sepBy a b) "x"),
      ("sepBy: dangling separator", "err/consumed", kind (sepBy a b) "abx"),
      ("sepBy1: none", "err/empty", kind (sepBy1 a b) "x"),
      ("endBy: none", "ok/empty", kind (endBy a b) "x"),
      ("endBy: item without separator", "err/consumed", kind (endBy a b) "ax"),
      ("endBy1: none", "err/empty", kind (endBy1 a b) "x"),
      ("sepEndBy: none", "ok/empty", kind (sepEndBy a b) "x"),
      ("sepEndBy1: one", "ok/consumed", kind (sepEndBy1 a b) "a"),
      ("between: open missing", "err/empty", kind (between a b a) "x"),
      ("between: close missing", "err/consumed", kind (between a b a) "aax"),
      ("chainl1: none", "err/empty", kind (chainl1 digitVal plus) "x"),
      ("chainl1: one term", "ok/consumed", kind (chainl1 digitVal plus) "1"),
      ("chainl1: operator without operand", "err/consumed", kind (chainl1 digitVal plus) "1+x"),
      ("chainr1: operator without operand", "err/consumed", kind (chainr1 digitVal plus) "1+x"),
      ("chainl: none", "ok/empty", kind (chainl digitVal plus 0) "x"),
      ("chainr: none", "ok/empty", kind (chainr digitVal plus 0) "x"),
      ("delay", "ok/consumed", kind (delay (fn () => a)) "a"),
      ("fix", "ok/consumed", kind (fix (fn _ => a)) "a"),
      ("string: partial match is not consumed", "err/empty", kind (string "abc") "abd"),
      ("string: empty literal", "ok/empty", kind (string "") "x"),
      ("spaces: none", "ok/empty", kind spaces "x"),
      ("spaces: some", "ok/consumed", kind spaces "  x"),
      ("integer: sign without digits", "err/consumed", kind integer "-x"),
      ("integer: no digits", "err/empty", kind integer "x"),
      ("keyword: prefix of a longer word", "err/empty", kind (keyword "let") "lettuce"),
      ("lookAhead: success is not consumed", "ok/empty", kind (lookAhead ab) "ab"),
      ("lookAhead: failure stays consumed", "err/consumed", kind (lookAhead ab) "ax"),
      ("lookAhead of try", "err/empty", kind (lookAhead (try ab)) "ax"),
      ("getPosition", "ok/empty", kind getPosition "a"),
      ("getInput", "ok/empty", kind getInput "a"),
      ("primitive: NONE", "err/empty", kind (primitive (fn _ => NONE) : int parser) "a"),
      ("primitive: same position", "ok/empty", kind (primitive (fn s => SOME (1, s))) "a"),
      ("primitive: moved on", "ok/consumed",
       kind (primitive (fn s => SOME (1, CharStream.advance 1 s))) "a"),
      ("spanned", "ok/consumed", kind (spanned a) "a"),
      ("void", "ok/consumed", kind (void a) "a"),
      ("sequence []", "ok/empty", kind (sequence ([] : char parser list)) "a"),
      ("sequence: second fails", "err/consumed", kind (sequence [a, b]) "ax"),
      ("map2: second fails", "err/consumed", kind (map2 (fn x => x) a b) "ax"),
      ("foldMany: none", "ok/empty", kind (foldMany (op +) 0 digitVal) "x"),
      ("foldMany: some", "ok/consumed", kind (foldMany (op +) 0 digitVal) "12"),
      ("foldMany: item fails after consuming", "err/consumed",
       kind (foldMany (fn (_, n) => n + 1) 0 ab) "abax"),
      ("many1Till: end first", "err/empty", kind (many1Till a b) "b"),
      ("many1Till: one item", "ok/consumed", kind (many1Till a b) "ab"),
      ("skipManyTill: end at once", "ok/consumed", kind (skipManyTill a b) "b"),
      ("skipManyTill: empty end at once", "ok/empty", kind (skipManyTill a eof) ""),
      ("skipManyTill: neither matches", "err/empty", kind (skipManyTill a b) "x"),
      ("skipManyTill: fails after items", "err/consumed", kind (skipManyTill a b) "aax"),
      ("countRange (0,2): none", "ok/empty", kind (countRange (0, 2) a) "x"),
      ("countRange (1,2): none", "err/empty", kind (countRange (1, 2) a) "x"),
      ("countRange (2,3): too few", "err/consumed", kind (countRange (2, 3) a) "ax"),
      ("countRange (2,1)", "ok/empty", kind (countRange (2, 1) a) "aaa"),
      ("region: empty failure", "err/empty", kind (region (fn e => e) a) "x"),
      ("region: consumed failure", "err/consumed", kind (region (fn e => e) ab) "ax"),
      ("observing: failure is not consumed", "ok/empty", kind (observing ab) "ax"),
      ("observing: success", "ok/consumed", kind (observing ab) "ab"),
      ("withRecovery: recovery consumes", "ok/consumed",
       kind (withRecovery (fn _ => anyChar) ab) "ax"),
      ("withRecovery: recovery is empty", "ok/empty",
       kind (withRecovery (fn _ => return #"?") ab) "ax"),
      ("withRecovery: recovery fails too", "err/consumed",
       kind (withRecovery (fn _ => fail "no") ab) "ax"),
      ("takeWhile: none", "ok/empty", kind (takeWhile Char.isDigit) "x"),
      ("takeWhile: some", "ok/consumed", kind (takeWhile Char.isDigit) "1x"),
      ("takeWhile1: none", "err/empty", kind (takeWhile1 Char.isDigit) "x"),
      ("skipWhile: none", "ok/empty", kind (skipWhile Char.isDigit) "x"),
      ("skipWhile: some", "ok/consumed", kind (skipWhile Char.isDigit) "1x"),
      ("stringCI: partial match", "err/empty", kind (stringCI "abc") "ABd"),
      ("stringCI: empty literal", "ok/empty", kind (stringCI "") "x"),
      ("crlf: lone carriage return", "err/empty", kind crlf "\rx"),
      ("endOfLine: lone carriage return", "err/empty", kind endOfLine "\rx") ]
  end

(* ---- monad, try and choice laws on sample inputs ---- *)
fun runLawTests () =
  let
    val () = section "laws"
    val inputs = ["", "a", "ab", "abc", "1", "12", "a1", "1a", "ax", "xa", " "]
    (* two parsers agree when, on every sample, they give the same result (or
       the same error) and the same consumed/empty outcome *)
    fun agree show (p, q) =
        List.all (fn s => showWith show (runParser p s) = showWith show (runParser q s)
                          andalso kind p s = kind q s)
                 inputs
    val a = char #"a" and b = char #"b"
    val ab = a >> b
    fun f c = if c = #"a" then b else digit
    fun g c = if Char.isDigit c then letter else return c
    val ps = [("a", a), ("digit", digit), ("a >> b", ab), ("try (a >> b)", try ab),
              ("anyChar", anyChar), ("return", return #"k"),
              ("fail", fail "no"), ("a <|> digit", a <|> digit)]
    fun each name law =
        List.app (fn (pn, p) => check (name ^ " [" ^ pn ^ "]") (law p)) ps
    val () = check "left identity: return x >>= f = f x"
                   (List.all (fn x => agree showChar (return x >>= f, f x))
                             [#"a", #"z", #"1"])
    val () = each "right identity: p >>= return = p"
                  (fn p => agree showChar (p >>= return, p))
    val () = each "associativity of >>="
                  (fn p => agree showChar ((p >>= f) >>= g,
                                           p >>= (fn x => f x >>= g)))
    val () = each "map id = id" (fn p => agree showChar ((fn x => x) <$> p, p))
    val () = each "try (try p) = try p" (fn p => agree showChar (try (try p), try p))
    val () = each "p <|> fail = p up to the message"
                  (fn p => List.all
                             (fn s => (case (runParser (p <|> fail "no") s, runParser p s) of
                                           (Ok x, Ok y) => x = y
                                         | (Err _, Err _) => true
                                         | _ => false)
                                      andalso kind (p <|> fail "no") s = kind p s)
                             inputs)
    val () = each "<|> is associative"
                  (fn p => agree showChar ((p <|> digit) <|> letter,
                                           p <|> (digit <|> letter)))
    val () = each "return x <|> p = return x"
                  (fn p => agree showChar (return #"r" <|> p, return #"r"))
    val () = each "the aliases are the operators"
                  (fn p => agree showChar (andThen p f, p >>= f)
                           andalso agree showChar (seqRight p digit, p >> digit)
                           andalso agree showChar (seqLeft p digit, p <* digit)
                           andalso agree showChar (orElse p digit, p <|> digit)
                           andalso agree showChar (map Char.toUpper p, Char.toUpper <$> p)
                           andalso agree showChar (label p "L", p <?> "L")
                           andalso agree showChar (ap (return Char.toUpper) p,
                                                   return Char.toUpper <*> p))
    val () = each "lookAhead p >> p = p"
                  (fn p => agree showChar (lookAhead p >> p, p))
    val () = each "void p = p >> return ()"
                  (fn p => agree showUnit (void p, p >> return ()))
    val () = each "sequence [p, q] = map2 pair p q"
                  (fn p => agree implode
                             (sequence [p, digit],
                              map2 (fn (x, y) => [x, y]) p digit))
    val () = each "fix (fn _ => p) = p"
                  (fn p => agree showChar (fix (fn _ => p), p))
    val () = each "region id p = p"
                  (fn p => agree showChar (region (fn e => e) p, p))
    val () = each "withRecovery fail p = p"
                  (fn p => agree showChar (withRecovery (fn _ => fail "r") p, p))
  in () end

(* ---- repetition over parsers that consume nothing must terminate ---- *)
fun runNoProgressTests () =
  let
    val () = section "no-progress repetition"
    val e = return 1
    val sepE = return ()
    val ints = showWith showInts
    val int = showWith Int.toString
  in
    rows
    [ ("many", "Ok []", ints (runParser (many e) "x")),
      ("many1", "Ok [1]", ints (runParser (many1 e) "x")),
      ("skipMany", "Ok ()", showWith showUnit (runParser (skipMany e) "x")),
      ("skipMany1", "Ok ()", showWith showUnit (runParser (skipMany1 e) "x")),
      ("sepBy", "Ok [1]", ints (runParser (sepBy e sepE) "x")),
      ("sepBy1", "Ok [1]", ints (runParser (sepBy1 e sepE) "x")),
      ("endBy", "Ok []", ints (runParser (endBy e sepE) "x")),
      ("endBy1", "Ok [1]", ints (runParser (endBy1 e sepE) "x")),
      ("sepEndBy", "Ok [1]", ints (runParser (sepEndBy e sepE) "x")),
      ("sepEndBy1", "Ok [1]", ints (runParser (sepEndBy1 e sepE) "x")),
      ("chainl1", "Ok 1", int (runParser (chainl1 e (return (op +))) "x")),
      ("chainr1", "Ok 1", int (runParser (chainr1 e (return (op +))) "x")),
      ("chainl", "Ok 1", int (runParser (chainl e (return (op +)) 0) "x")),
      ("chainr", "Ok 1", int (runParser (chainr e (return (op +)) 0) "x")),
      ("manyTill", at (1, 1) ^ "expected ';'",
       ints (runParser (manyTill e (char #";")) "x")),
      ("many1Till", at (1, 1) ^ "expected ';'",
       ints (runParser (many1Till e (char #";")) "x")),
      ("skipManyTill", at (1, 1) ^ "expected ';'",
       showWith showChar (runParser (skipManyTill e (char #";")) "x")),
      ("foldMany", "Ok 0", int (runParser (foldMany (op +) 0 e) "x")),
      ("countRange keeps the required empty matches", "Ok [1,1]",
       ints (runParser (countRange (2, 5) e) "x")),
      ("countRange (0, n)", "Ok []", ints (runParser (countRange (0, 5) e) "x")),
      ("count", "Ok [1,1,1]", ints (runParser (count 3 e) "x")),
      ("takeWhile on a predicate that is never true", "Ok ",
       showWith (fn s => s) (runParser (takeWhile (fn _ => false)) "x")),
      ("many of an empty takeWhile", "Ok 0",
       int (runParser (List.length <$> many (takeWhile Char.isDigit)) "x")) ]
  end

(* ---- large inputs: the loops must not be quadratic or blow the stack ---- *)
fun runLargeInputTests () =
  let
    val () = section "large inputs"
    val n = 100000
    (* chainl1 nests one stack level per term (the loops below do not), so it
       gets a smaller input: CI's Poly/ML has not run a deep-recursion test *)
    val nChain = 20000
    val digits = CharVector.tabulate (n, fn i => Char.chr (48 + i mod 10))
    val commas = String.concatWith "," (List.tabulate (n, fn _ => "1"))
    val sums = String.concatWith "+" (List.tabulate (nChain, fn _ => "1"))
    fun len r = case r of Ok xs => List.length xs | Err _ => ~1
    val () = checkInt "many: 100000 items" (n, len (runParser (many digit) digits))
    val () = checkInt "sepBy: 100000 items"
                      (n, len (runParser (sepBy digit (char #",")) commas))
    val () = checkInt "chainl1: 20000 terms"
                      (nChain, case runParser (chainl1 digitVal plus) sums of
                              Ok v => v | Err _ => ~1)
    val () = checkInt "foldMany: 100000 items"
                      (n, case runParser (foldMany (fn (_, k) => k + 1) 0 digit) digits of
                              Ok v => v | Err _ => ~1)
    val () = checkInt "takeWhile: 100000 characters"
                      (n, case runParser (takeWhile Char.isDigit) digits of
                              Ok s => String.size s | Err _ => ~1)
    val () = checkInt "manyTill: 100000 items"
                      (n, len (runParser (manyTill digit eof) digits))
    val () = check "skipManyTill: 100000 items"
                   (case runParser (skipManyTill digit eof) digits of
                        Ok () => true | Err _ => false)
    val () = checkInt "countRange: 100000 items"
                      (n, len (runParser (countRange (0, n) digit) (digits ^ "7")))
    val d5000 = String.substring (digits, 1, 5000)
    val () = check "integerInf: 5000 digits round-trip"
                   (case runParser integerInf d5000 of
                        Ok v => IntInf.toString v = d5000 | Err _ => false)
  in () end

(* ---- the new core combinators ---- *)
fun runCoreAdditionTests () =
  let
    val () = section "core additions"
    val ints = showWith showInts
    val int = showWith Int.toString
    val str = showWith (fn s => s)
    fun span (x, a, b) = x ^ " " ^ showPosn a ^ " " ^ showPosn b
    val word = implode <$> many1 letter
    val () = rows
      [ ("lookAhead returns the value and consumes nothing", "Ok a,a",
         str (runParser (lookAhead anyChar >>= (fn x =>
                           anyChar >>= (fn y => return (implode [x, #",", y])))) "ab")),
        ("lookAhead of a longer parser", "Ok ab|ab",
         str (runParser (lookAhead (string "ab") >>= (fn x =>
                           string "ab" >>= (fn y => return (x ^ "|" ^ y)))) "ab")),
        ("lookAhead at end of input", at (1, 1) ^ "expected any item",
         str (runParser (String.str <$> lookAhead anyChar) "")),
        ("lookAhead eof", "Ok ()", showWith showUnit (runParser (lookAhead eof) "")),
        ("getPosition at the start", "Ok 1:1@0",
         showWith showPosn (runParser getPosition "abc")),
        ("getPosition after input", "Ok 2:2@4",
         showWith showPosn (runParser (string "ab\nc" >> getPosition) "ab\ncd")),
        ("getPosition on empty input", "Ok 1:1@0",
         showWith showPosn (runParser getPosition "")),
        ("getInput is the unread input", "Ok cd",
         str (runParser (string "ab" >> (CharStream.remaining <$> getInput)) "abcd")),
        ("getInput at the end", "Ok ",
         str (runParser (string "ab" >> (CharStream.remaining <$> getInput)) "ab")),
        ("spanned: value, start, end", "Ok abc 1:1@0 1:4@3",
         showWith span (runParser (spanned word) "abc def")),
        ("spanned in the middle of a line", "Ok def 2:1@4 2:4@7",
         showWith span (runParser (string "abc\n" >> spanned word) "abc\ndef")),
        ("spanned of a parser that reads nothing", "Ok  1:1@0 1:1@0",
         showWith span (runParser (spanned (return "")) "abc")),
        ("spanned failure is the parser's", at (1, 1) ^ "expected letter",
         showWith span (runParser (spanned word) "1")),
        ("satMap converts", "Ok 7",
         int (runParser (satMap (fn c => if Char.isDigit c
                                         then SOME (Char.ord c - 48) else NONE)) "7")),
        ("satMap rejects", at (1, 1) ^ "unexpected input",
         int (runParser (satMap (fn _ => NONE)) "7")),
        ("satMap at end of input", at (1, 1) ^ "expected more input",
         int (runParser (satMap (fn _ => SOME 1)) "")),
        ("satMap takes a label", at (1, 1) ^ "expected number",
         int (runParser (satMap (fn _ => NONE) <?> "number") "7")),
        ("void drops the value", "Ok ()", showWith showUnit (runParser (void digit) "1")),
        ("void keeps the failure", at (1, 1) ^ "expected digit",
         showWith showUnit (runParser (void digit) "x")),
        ("sequence []", "Ok []", ints (runParser (sequence []) "12")),
        ("sequence runs in order", "Ok [1,2,3]",
         ints (runParser (sequence [digitVal, digitVal, digitVal]) "1234")),
        ("sequence stops at the first failure", at (1, 2) ^ "expected digit",
         ints (runParser (sequence [digitVal, digitVal, digitVal]) "1x3")),
        ("map2 combines two values", "Ok 12",
         int (runParser (map2 (fn (a, b) => a * 10 + b) digitVal digitVal) "12")),
        ("map2 with different types", "Ok a1",
         str (runParser (map2 (fn (c, n) => String.str c ^ Int.toString n)
                              letter digitVal) "a1")),
        ("map2 second fails", at (1, 2) ^ "expected digit",
         int (runParser (map2 (op +) digitVal digitVal) "1x")),
        ("foldMany sums", "Ok 10", int (runParser (foldMany (op +) 0 digitVal) "1234x")),
        ("foldMany on nothing gives the seed", "Ok 42",
         int (runParser (foldMany (op +) 42 digitVal) "x")),
        ("foldMany folds left to right", "Ok 321",
         str (runParser (foldMany (fn (c, acc) => String.str c ^ acc) "" digit) "123")),
        ("many1Till one item", "Ok [1]",
         ints (runParser (many1Till digitVal (char #";")) "1;")),
        ("many1Till several", "Ok [1,2,3]",
         ints (runParser (many1Till digitVal (char #";")) "123;")),
        ("many1Till needs an item before the end", at (1, 1) ^ "expected digit",
         ints (runParser (many1Till digitVal (char #";")) ";")),
        ("many1Till without the end", at (1, 3) ^ "expected digit",
         ints (runParser (many1Till digitVal (char #";")) "12")),
        ("skipManyTill returns the end's value", "Ok ;",
         showWith showChar (runParser (skipManyTill digit (oneOf ";.")) "123;")),
        ("skipManyTill with nothing to skip", "Ok .",
         showWith showChar (runParser (skipManyTill digit (oneOf ";.")) ".")),
        ("skipManyTill tries the end first", "Ok 1",
         showWith showChar (runParser (skipManyTill anyChar digit) "ab12")),
        ("skipManyTill without the end", at (1, 3) ^ "expected any item",
         showWith showChar (runParser (skipManyTill anyChar (char #";")) "ab")),
        ("skipManyTill: a line comment", "Ok x",
         showWith showChar
           (runParser (string "//" >> skipManyTill anyChar newline >> anyChar) "// c\nx")),
        ("fix: the example in parsec.sig", "Ok ()|b",
         case runParserRest (fix (fn self => (char #"a" >> self) <|> return ())) "aaab" of
             Ok ((), rest) => "Ok ()|" ^ CharStream.remaining rest
           | Err e => errorToString e),
        ("fix: a recursive grammar in one expression", "Ok 3",
         int (runParser (fix (fn self =>
                (char #"(" >> self >>= (fn n => char #")" >> return (n + 1)))
                <|> return 0)) "((()))")),
        ("fix: failure inside the recursion", at (1, 5) ^ "expected ')'",
         int (runParser (fix (fn self =>
                (char #"(" >> self >>= (fn n => char #")" >> return (n + 1)))
                <|> return 0)) "((()")),
        ("unexpected after other input", at (1, 2) ^ "unexpected digit",
         int (runParser (letter >> lookAhead digit >> unexpected "digit") "a1")) ]

    (* countRange against a reference: with k digits available it reads
       min (k, hi) of them, or fails when k < lo *)
    val () =
      List.app
        (fn (lo, hi) =>
           check ("countRange (" ^ Int.toString lo ^ ", " ^ Int.toString hi
                  ^ ") matches the reference for 0..6 items")
             (List.all
                (fn k =>
                   let
                     val input = CharVector.tabulate (k, fn _ => #"7") ^ "x"
                     val expected =
                         if hi < lo orelse hi <= 0 then SOME 0
                         else if k < lo then NONE
                         else SOME (Int.min (k, hi))
                     val actual =
                         case runParser (countRange (lo, hi) digit) input of
                             Ok xs => SOME (List.length xs) | Err _ => NONE
                   in expected = actual end)
                [0, 1, 2, 3, 4, 5, 6]))
        [(0, 0), (0, 1), (0, 3), (1, 1), (1, 3), (2, 2), (2, 4), (3, 5), (5, 5),
         (4, 2), (~2, 2), (~3, ~1), (0, ~1), (6, 9)]
    val () = rows
      [ ("countRange stops at the upper bound", "Ok [7,7]|7",
         case runParserRest (countRange (1, 2) digitVal) "777" of
             Ok (xs, rest) => "Ok " ^ showInts xs ^ "|" ^ CharStream.remaining rest
           | Err e => errorToString e),
        ("countRange too few", at (1, 2) ^ "expected digit",
         ints (runParser (countRange (2, 3) digitVal) "7x")),
        ("countRange keeps a consumed failure in the optional part",
         at (1, 4) ^ "expected 'b'",
         showWith (fn _ => "?")
                  (runParser (countRange (1, 3) (char #"a" >> char #"b")) "abax")) ]

    (* foldMany against List.foldl over many *)
    val () = check "foldMany f z p = foldl f z <$> many p on samples"
               (List.all
                  (fn s => runParser (foldMany (fn (d, acc) => acc * 3 + d) 1 digitVal) s
                           = runParser (List.foldl (fn (d, acc) => acc * 3 + d) 1
                                        <$> many digitVal) s)
                  ["", "1", "12", "987", "12x", "x", "0000"])

    (* errors as values *)
    fun moved (e : error) : error =
        { pos = { line = 9, col = 9, off = 99 }, expected = #expected e,
          msg = SOME ("in a list: " ^ errorMessage e) }
    val () = rows
      [ ("region rewrites the error", "parse error at line 9, column 9: in a list: expected digit",
         int (runParser (region moved digitVal) "x")),
        ("region rewrites a consumed failure too",
         "parse error at line 9, column 9: in a list: expected digit",
         int (runParser (region moved (letter >> digitVal)) "ax")),
        ("region leaves success alone", "Ok 5", int (runParser (region moved digitVal) "5")),
        ("observing success", "Ok Ok 5",
         showWith int (runParser (observing digitVal) "5")),
        ("observing failure yields the error", "Ok " ^ at (1, 2) ^ "expected digit",
         showWith int (runParser (observing (letter >> digitVal)) "ax")),
        ("observing rewinds after a failure", "Ok a",
         showWith showChar (runParser (observing (letter >> digitVal) >> anyChar) "ax")),
        ("observing lists each label once", "Ok " ^ at (1, 1) ^ "expected digit",
         showWith int (runParser (observing (digitVal <|> digitVal)) "x")),
        ("withRecovery: no failure, no recovery", "Ok 5",
         int (runParser (withRecovery (fn _ => return ~1) digitVal) "5")),
        ("withRecovery replaces a failure", "Ok ~1",
         int (runParser (withRecovery (fn _ => return ~1) digitVal) "x")),
        ("withRecovery runs from where the parser started", "Ok a",
         showWith showChar
           (runParser (withRecovery (fn _ => anyChar) (letter >> digit)) "ax")),
        ("withRecovery hands over the error", "Ok expected digit",
         str (runParser (withRecovery (fn e => return (errorMessage e))
                                      (letter >> (String.str <$> digit))) "ax")),
        ("withRecovery reports the first error if recovery fails",
         at (1, 2) ^ "expected digit",
         showWith showChar
           (runParser (withRecovery (fn _ => fail "recovery failed") (letter >> digit)) "ax")),
        ("withRecovery: skip a bad statement and carry on", "Ok [1,~1,3]",
         ints (runParser
                 (many (withRecovery
                          (fn _ => skipManyTill anyChar (char #";") >> return ~1)
                          (digitVal <* char #";")))
                 "1;x2;3;")) ]

    (* primitive *)
    val two = primitive (fn (s : stream) =>
                if String.size (CharStream.remaining s) >= 2
                then SOME (String.substring (CharStream.remaining s, 0, 2),
                           CharStream.advance 2 s)
                else NONE)
    val () = rows
      [ ("primitive reads from the stream", "Ok ab", str (runParser two "abc")),
        ("primitive leaves the rest", "Ok c",
         showWith showChar (runParser (two >> anyChar) "abc")),
        ("primitive NONE has no expected set", at (1, 2) ^ "unexpected input",
         str (runParser (anyChar >> two) "ab")),
        ("primitive takes a label", at (1, 1) ^ "expected two characters",
         str (runParser (two <?> "two characters") "a")),
        ("primitive tracks lines", "Ok 2:2@2",
         showWith showPosn (runParser (two >> getPosition) "\nab")) ]

    (* runParserRest *)
    val () = rows
      [ ("runParserRest returns what is left", "Ok 12|rest",
         case runParserRest (implode <$> many digit) "12rest" of
             Ok (v, rest) => "Ok " ^ v ^ "|" ^ CharStream.remaining rest
           | Err e => errorToString e),
        ("runParserRest: nothing left", "Ok 12|",
         case runParserRest (implode <$> many digit) "12" of
             Ok (v, rest) => "Ok " ^ v ^ "|" ^ CharStream.remaining rest
           | Err e => errorToString e),
        ("runParserRest: position reached", "Ok 2:1@3",
         case runParserRest (string "ab\n") "ab\ncd" of
             Ok (_, rest) => "Ok " ^ showPosn (CharStream.pos rest)
           | Err e => errorToString e),
        ("runParserRest: failure is the same error", at (1, 1) ^ "expected digit",
         case runParserRest digit "x" of
             Ok _ => "Ok" | Err e => errorToString e),
        ("runParserRest: parsing can resume", "Ok 34",
         case runParserRest (count 2 digit) "1234" of
             Ok (_, rest) =>
               (case CharParsecCore.runParser (many digit) rest of
                    CharParsecCore.Ok cs => "Ok " ^ implode cs
                  | CharParsecCore.Err _ => "Err")
           | Err e => errorToString e) ]
  in () end

(* ---- stream constructors ---- *)
structure IntStream = ListStream (type t = int val show = Int.toString)
structure IP = ParsecFn (IntStream)

fun runStreamTests () =
  let
    val () = section "streams"
    val src = "ab\ncd\n\nx"
    val s0 = CharStream.fromString src
    (* reference for `advance`: n single steps with uncons *)
    fun step (0, s) = s
      | step (n, s) = (case CharStream.uncons s of
                           SOME (_, s') => step (n - 1, s') | NONE => s)
    val () = rows
      [ ("fromString starts at 1:1@0", "1:1@0", showPosn (CharStream.pos s0)),
        ("startPos", "1:1@0", showPosn CharStream.startPos),
        ("fromString is the record callers used to write", "true",
         Bool.toString (s0 = { src = src, pos = { line = 1, col = 1, off = 0 } })),
        ("remaining of a fresh stream", src, CharStream.remaining s0),
        ("remaining of an empty stream", "", CharStream.remaining (CharStream.fromString "")),
        ("advance 0 changes nothing", "1:1@0", showPosn (CharStream.pos (CharStream.advance 0 s0))),
        ("advance by a negative count changes nothing", "1:1@0",
         showPosn (CharStream.pos (CharStream.advance ~5 s0))),
        ("advance over a newline", "2:1@3", showPosn (CharStream.pos (CharStream.advance 3 s0))),
        ("advance stops at the end", "4:2@8",
         showPosn (CharStream.pos (CharStream.advance 1000 s0))),
        ("remaining after advance", "cd\n\nx", CharStream.remaining (CharStream.advance 3 s0)),
        ("remaining at the end", "", CharStream.remaining (CharStream.advance 8 s0)),
        ("fromStringAt keeps the given line and column", "10:5@0",
         showPosn (CharStream.pos (CharStream.fromStringAt { line = 10, col = 5, off = 0 } "abc"))),
        ("fromStringAt starts reading at the offset", "c",
         CharStream.remaining (CharStream.fromStringAt { line = 1, col = 3, off = 2 } "abc")),
        ("fromStringAt clamps a negative offset", "1:1@0",
         showPosn (CharStream.pos (CharStream.fromStringAt { line = 1, col = 1, off = ~4 } "abc"))),
        ("fromStringAt clamps an offset past the end", "1:1@3",
         showPosn (CharStream.pos (CharStream.fromStringAt { line = 1, col = 1, off = 99 } "abc"))),
        ("uncons past a clamped offset is NONE", "true",
         Bool.toString (not (isSome (CharStream.uncons
            (CharStream.fromStringAt { line = 1, col = 1, off = 99 } "abc"))))) ]
    val () = check "advance n = n steps of uncons, for every n"
               (List.all (fn n => CharStream.advance n s0 = step (n, s0))
                         (List.tabulate (12, fn i => i)))
    val () = check "advance composes"
               (List.all (fn (i, j) =>
                            CharStream.advance j (CharStream.advance i s0)
                            = CharStream.advance (i + j) s0)
                         [(0, 0), (1, 2), (3, 3), (2, 6), (5, 9), (8, 1)])

    (* runParserAt *)
    val p10 = { line = 10, col = 5, off = 0 }
    val () = rows
      [ ("runParserAt reports positions from the given start",
         "parse error at line 10, column 7: expected digit",
         errStr (runParserAt p10 (string "ab" >> digit) "abx")),
        ("runParserAt: a newline still resets the column",
         "parse error at line 11, column 1: expected digit",
         errStr (runParserAt p10 (string "ab\n" >> digit) "ab\nx")),
        ("runParserAt at the default start is runParser", "Ok 1:1@0",
         showWith showPosn (runParserAt CharStream.startPos getPosition "abc")),
        ("runParserAt can start inside the string", "Ok c",
         showWith showChar (runParserAt { line = 1, col = 3, off = 2 } anyChar "abc")),
        ("runParserAt past the end sees end of input", "Ok ()",
         showWith showUnit (runParserAt { line = 1, col = 1, off = 99 } eof "abc")) ]

    (* ListStream *)
    val l0 = IntStream.fromList [10, 20, 30]
    val () = check "fromList is the record callers used to write"
               (l0 = { toks = [10, 20, 30], idx = 0 })
    val () = checkIntList "ListStream.remaining" ([10, 20, 30], IntStream.remaining l0)
    val () = checkIntList "ListStream.remaining of []" ([], IntStream.remaining (IntStream.fromList []))
    val () = checkIntList "ListStream.remaining after one uncons"
               ([20, 30], case IntStream.uncons l0 of
                              SOME (_, s) => IntStream.remaining s | NONE => [~1])
    val () = checkIntList "runParserRest over a token list returns the unread tokens"
               ([30], case IP.runParserRest (IP.count 2 IP.anyItem) l0 of
                          IP.Ok (_, rest) => IntStream.remaining rest
                        | IP.Err _ => [~1])
    val () = checkIntList "getInput over a token list"
               ([20, 30], case IP.runParser (IP.seqRight IP.anyItem IP.getInput) l0 of
                              IP.Ok rest => IntStream.remaining rest
                            | IP.Err _ => [~1])
    val tokErr = IP.runParser (IP.seqRight IP.anyItem (IP.sat (fn n => n > 99))) l0
    val () = rows
      [ ("token stream: errorToString speaks of line and column",
         "parse error at line 1, column 2: unexpected input",
         case tokErr of IP.Err e => IP.errorToString e | IP.Ok _ => "Ok"),
        ("token stream: showPos and errorMessage give the stream's own wording",
         "parse error at token 1: unexpected input",
         case tokErr of
             IP.Err e => "parse error at " ^ IP.showPos (#pos e) ^ ": " ^ IP.errorMessage e
           | IP.Ok _ => "Ok"),
        ("token stream: showItem", "20", IP.showItem 20),
        ("token stream: unexpected with showItem",
         "parse error at line 1, column 2: unexpected 20",
         case IP.runParser
                (IP.seqRight IP.anyItem
                   (IP.andThen (IP.lookAhead IP.anyItem)
                               (fn n => IP.unexpected (IP.showItem n) : int IP.parser))) l0 of
             IP.Err e => IP.errorToString e | IP.Ok _ => "Ok"),
        ("token stream: satMap extracts a payload", "40",
         case IP.runParser (IP.satMap (fn n => if n = 10 then SOME (n * 4) else NONE)) l0 of
             IP.Ok n => Int.toString n | IP.Err _ => "Err"),
        ("token stream: getPosition counts tokens", "1:3@2",
         case IP.runParser (IP.seqRight (IP.count 2 IP.anyItem) IP.getPosition) l0 of
             IP.Ok p => showPosn p | IP.Err _ => "Err") ]
  in () end

(* ---- character classes and index scanners ---- *)
fun runCharTests () =
  let
    val () = section "character primitives"
    val all = List.tabulate (256, Char.chr)
    (* a one-character parser against the Basis predicate it is documented as *)
    fun classOk p pred =
        List.all (fn c => (case runParser p (String.str c) of
                               Ok c' => c' = c andalso pred c
                             | Err _ => not (pred c)))
                 all
    val () = check "space = Char.isSpace on all 256 characters" (classOk space Char.isSpace)
    val () = check "upper = Char.isUpper on all 256 characters" (classOk upper Char.isUpper)
    val () = check "lower = Char.isLower on all 256 characters" (classOk lower Char.isLower)
    val () = check "alphaNum = Char.isAlphaNum on all 256 characters"
                   (classOk alphaNum Char.isAlphaNum)
    val () = check "hexDigit = Char.isHexDigit on all 256 characters"
                   (classOk hexDigit Char.isHexDigit)
    val () = check "octDigit = 0..7 on all 256 characters"
                   (classOk octDigit (fn c => Char.ord c >= 48 andalso Char.ord c <= 55))
    val () = check "newline = \\n on all 256 characters" (classOk newline (fn c => c = #"\n"))
    val () = check "tab = \\t on all 256 characters" (classOk tab (fn c => c = #"\t"))
    val () = check "digit = Char.isDigit on all 256 characters" (classOk digit Char.isDigit)
    val () = check "letter = Char.isAlpha on all 256 characters" (classOk letter Char.isAlpha)
    val () = rows
      [ ("space label", at (1, 1) ^ "expected space", errStr (runParser space "x")),
        ("newline label", at (1, 1) ^ "expected lf new-line", errStr (runParser newline "x")),
        ("tab label", at (1, 1) ^ "expected tab", errStr (runParser tab "x")),
        ("upper label", at (1, 1) ^ "expected uppercase letter", errStr (runParser upper "x")),
        ("lower label", at (1, 1) ^ "expected lowercase letter", errStr (runParser lower "X")),
        ("alphaNum label", at (1, 1) ^ "expected letter or digit", errStr (runParser alphaNum "-")),
        ("hexDigit label", at (1, 1) ^ "expected hexadecimal digit", errStr (runParser hexDigit "g")),
        ("octDigit label", at (1, 1) ^ "expected octal digit", errStr (runParser octDigit "8")),
        ("class at end of input", at (1, 1) ^ "expected space", errStr (runParser space "")),
        ("crlf returns a newline", "Ok \n", showWith showChar (runParser crlf "\r\nx")),
        ("crlf moves to the next line", "Ok 2:1@2",
         showWith showPosn (runParser (crlf >> getPosition) "\r\nx")),
        ("crlf needs both characters", at (1, 1) ^ "expected crlf new-line",
         errStr (runParser crlf "\rx")),
        ("crlf rejects a bare newline", at (1, 1) ^ "expected crlf new-line",
         errStr (runParser crlf "\n")),
        ("crlf at end of input", at (1, 1) ^ "expected crlf new-line", errStr (runParser crlf "")),
        ("endOfLine accepts lf", "Ok \n", showWith showChar (runParser endOfLine "\n")),
        ("endOfLine accepts crlf", "Ok \n", showWith showChar (runParser endOfLine "\r\n")),
        ("endOfLine label", at (1, 1) ^ "expected new-line", errStr (runParser endOfLine "x")),
        ("endOfLine: lines of a mixed file", "Ok [a,b,c]",
         showWith showStrs
           (runParser (many (takeWhile1 Char.isAlpha <* endOfLine) <* eof) "a\nb\r\nc\n")),
        ("stringCI ignores case", "Ok SeLeCt",
         showWith (fn s => s) (runParser (stringCI "select") "SeLeCt *")),
        ("stringCI returns the input's spelling", "Ok select",
         showWith (fn s => s) (runParser (stringCI "SELECT") "select")),
        ("stringCI leaves non-letters alone", at (1, 1) ^ "expected \"a-b\"",
         errStr (runParser (stringCI "a-b") "a_b")),
        ("stringCI mismatch is reported at the start", at (1, 1) ^ "expected \"abc\"",
         errStr (runParser (stringCI "abc") "ABd")),
        ("stringCI cut short", at (1, 1) ^ "expected \"abc\"",
         errStr (runParser (stringCI "abc") "ab")),
        ("stringCI of the empty string", "Ok ",
         showWith (fn s => s) (runParser (stringCI "") "x")),
        ("stringCI is atomic", "Ok abd",
         showWith (fn s => s) (runParser (stringCI "abc" <|> string "abd") "abd")),
        ("takeWhile takes the run", "Ok 123",
         showWith (fn s => s) (runParser (takeWhile Char.isDigit) "123abc")),
        ("takeWhile may take nothing", "Ok ",
         showWith (fn s => s) (runParser (takeWhile Char.isDigit) "abc")),
        ("takeWhile to the end of input", "Ok 123",
         showWith (fn s => s) (runParser (takeWhile Char.isDigit <* eof) "123")),
        ("takeWhile on empty input", "Ok ",
         showWith (fn s => s) (runParser (takeWhile Char.isDigit) "")),
        ("takeWhile tracks lines", "Ok 3:3@5",
         showWith showPosn (runParser (takeWhile (fn c => c <> #"x") >> getPosition) "a\n\nbcx")),
        ("takeWhile1 takes the run", "Ok abc",
         showWith (fn s => s) (runParser (takeWhile1 Char.isAlpha) "abc1")),
        ("takeWhile1 needs one character", at (1, 1) ^ "unexpected input",
         errStr (runParser (takeWhile1 Char.isAlpha) "1")),
        ("takeWhile1 at end of input", at (1, 1) ^ "unexpected input",
         errStr (runParser (takeWhile1 Char.isAlpha) "")),
        ("takeWhile1 takes a label", at (1, 1) ^ "expected a word",
         errStr (runParser (takeWhile1 Char.isAlpha <?> "a word") "1")),
        ("skipWhile skips the run", "Ok x",
         showWith showChar (runParser (skipWhile Char.isSpace >> anyChar) " \n\t x")),
        ("skipWhile may skip nothing", "Ok x",
         showWith showChar (runParser (skipWhile Char.isSpace >> anyChar) "x")),
        ("skipWhile tracks lines", "Ok 2:3@4",
         showWith showPosn (runParser (skipWhile Char.isSpace >> getPosition) " \n  x")) ]

    (* a stream record written by hand may have its offset past the end of
       the text; the scanners must treat that as end of input, like `sat` *)
    val past = { src = "ab", pos = { line = 1, col = 1, off = 5 } }
    fun onPast show p =
        (case CharParsecCore.runParser p past of
             CharParsecCore.Ok v => "Ok " ^ show v
           | CharParsecCore.Err _ => "Err")
        handle Subscript => "Subscript"
    val () = rows
      [ ("takeWhile on a stream whose offset is past the end", "Ok ",
         onPast (fn s => s) (takeWhile Char.isDigit)),
        ("takeWhile1 on a stream whose offset is past the end", "Err",
         onPast (fn s => s) (takeWhile1 Char.isDigit)),
        ("skipWhile on a stream whose offset is past the end", "Ok ()",
         onPast showUnit (skipWhile Char.isDigit)),
        ("spaces on a stream whose offset is past the end", "Ok ()",
         onPast showUnit spaces),
        ("identifier on a stream whose offset is past the end", "Err",
         onPast (fn s => s) (identifier Char.isAlpha Char.isAlpha)),
        ("stringCI on a stream whose offset is past the end", "Err",
         onPast (fn s => s) (stringCI "a")) ]

    (* the scanners against the char-by-char definitions they replace *)
    val samples = ["", "abc", "123", "12ab", "ab12", " \n\t x", "a\nb", "  ", "\n\n", "-12",
                   "~7", "-", "~", "--1", "x1_y z", "007", "1 2", "\t1"]
    fun same show (p, q) =
        List.all (fn s =>
                    showWith show (runParser (p >>= (fn v => getPosition >>= (fn e =>
                                     return (v, e)))) s)
                    = showWith show (runParser (q >>= (fn v => getPosition >>= (fn e =>
                                       return (v, e)))) s)
                    andalso kind p s = kind q s)
                 samples
    fun withPos show (v, e) = show v ^ " " ^ showPosn e
    val () = check "takeWhile p = implode <$> many (sat p)"
               (same (withPos (fn s => s))
                     (takeWhile Char.isAlpha, implode <$> many (sat Char.isAlpha)))
    val () = check "takeWhile1 p = implode <$> many1 (sat p), apart from end of input"
               (List.all (fn s =>
                            (case (runParser (takeWhile1 Char.isDigit) s,
                                   runParser (implode <$> many1 (sat Char.isDigit)) s) of
                                 (Ok a, Ok b) => a = b
                               | (Err a, Err b) => #pos a = #pos b
                               | _ => false))
                         samples)
    val () = check "skipWhile p = skipMany (sat p)"
               (same (withPos showUnit)
                     (skipWhile Char.isSpace, skipMany (sat Char.isSpace)))
    (* `spaces`, `identifier` and `integerInf` now use the scanners; these are
       their earlier definitions, which they must still match exactly *)
    val oldSpaces = many (sat Char.isSpace) >>= (fn _ => return ())
    fun oldIdentifier isFirst isRest =
        lexeme (sat isFirst >>= (fn c =>
                many (sat isRest) >>= (fn cs => return (implode (c :: cs)))))
    val oldIntegerInf =
        let
          val sign = (char #"~" >> return (~1 : IntInf.int))
                     <|> (char #"-" >> return (~1 : IntInf.int))
                     <|> return (1 : IntInf.int)
        in
          sign >>= (fn sgn =>
            many1 digit >>= (fn ds =>
              case IntInf.fromString (implode ds) of
                  SOME n => return (sgn * n)
                | NONE => fail "invalid integer literal"))
        end
    val () = check "spaces is unchanged (results, errors, positions, consumption)"
               (same (withPos showUnit) (spaces, oldSpaces))
    val () = check "identifier is unchanged (results, errors, positions, consumption)"
               (same (withPos (fn s => s))
                     (identifier Char.isAlpha (fn c => Char.isAlphaNum c orelse c = #"_"),
                      oldIdentifier Char.isAlpha (fn c => Char.isAlphaNum c orelse c = #"_")))
    val () = check "integerInf is unchanged (results, errors, positions, consumption)"
               (same (withPos IntInf.toString) (integerInf, oldIntegerInf))
  in () end

(* ---- errorPretty ---- *)
fun runPrettyTests () =
  let
    val () = section "errorPretty"
    fun err (l, c, off) what : error =
        { pos = { line = l, col = c, off = off }, expected = [what], msg = NONE }
    fun pretty file source e = errorPretty { file = file, source = source } e
    val two = "val x = 1\nval y = ;\nval z = 3\n"
  in
    rows
    [ ("one line", "1:9: expected digit\n  1 | val x = ;\n    |         ^",
       pretty NONE "val x = ;" (err (1, 9, 8) "digit")),
      ("with a file name", "input.sml:1:9: expected digit\n  1 | val x = ;\n    |         ^",
       pretty (SOME "input.sml") "val x = ;" (err (1, 9, 8) "digit")),
      ("a line in the middle", "2:9: expected digit\n  2 | val y = ;\n    |         ^",
       pretty NONE two (err (2, 9, 18) "digit")),
      ("first column", "3:1: expected x\n  3 | val z = 3\n    | ^",
       pretty NONE two (err (3, 1, 20) "x")),
      ("at the newline that ends a line", "1:10: expected x\n  1 | val x = 1\n    |          ^",
       pretty NONE two (err (1, 10, 9) "x")),
      ("at the end of input after a final newline", "4:1: expected x\n  4 | \n    | ^",
       pretty NONE two (err (4, 1, 30) "x")),
      ("at the end of input without a final newline", "1:4: expected x\n  1 | abc\n    |    ^",
       pretty NONE "abc" (err (1, 4, 3) "x")),
      ("empty source", "1:1: expected x\n  1 | \n    | ^", pretty NONE "" (err (1, 1, 0) "x")),
      ("the gutter widens with the line number",
       "12:3: expected x\n  12 | abc\n     |   ^",
       pretty NONE "abc" (err (12, 3, 2) "x")),
      ("tabs are repeated in the caret line", "1:7: expected x\n  1 | \tfoo(\t)\n    | \t    \t^",
       pretty NONE "\tfoo(\t)" (err (1, 7, 6) "x")),
      ("error on the newline of a crlf line: no carriage return either",
       "1:4: expected x\n  1 | ab\n    |    ^", pretty NONE "ab\r\ncd" (err (1, 4, 3) "x")),
      ("error on the carriage return of a crlf line",
       "1:3: expected x\n  1 | ab\n    |   ^", pretty NONE "ab\r\ncd" (err (1, 3, 2) "x")),
      ("the carriage return of a crlf line is not printed",
       "1:2: expected x\n  1 | ab\n    |  ^", pretty NONE "ab\r\ncd" (err (1, 2, 1) "x")),
      ("second line of a crlf file", "2:2: expected x\n  2 | cd\n    |  ^",
       pretty NONE "ab\r\ncd\r\n" (err (2, 2, 5) "x")),
      ("an offset past the end is clamped", "1:9: expected x\n  1 | abc\n    |    ^",
       pretty NONE "abc" (err (1, 9, 99) "x")),
      ("a negative offset is clamped", "1:1: expected x\n  1 | abc\n    | ^",
       pretty NONE "abc" (err (1, 1, ~3) "x")),
      ("a message replaces the expected set", "1:1: boom\n  1 | abc\n    | ^",
       pretty NONE "abc" { pos = { line = 1, col = 1, off = 0 }, expected = ["x"],
                           msg = SOME "boom" }),
      ("several expected items", "1:1: expected a or b\n  1 | abc\n    | ^",
       pretty NONE "abc" { pos = { line = 1, col = 1, off = 0 }, expected = ["a", "b"],
                           msg = NONE }),
      ("from a real parse",
       "calc:2:7: expected digit\n  2 |   1 + * 2\n    |       ^",
       let val source = "\n  1 + * 2\n"
       in case parse (chainl1 (lexeme integer) (lexeme plus)) source of
              Err e => pretty (SOME "calc") source e
            | Ok _ => "Ok"
       end),
      ("from runParserAt, the line number is the caller's",
       "40:3: expected digit\n  40 | ab?\n     |   ^",
       case runParserAt { line = 40, col = 1, off = 0 } (string "ab" >> digit) "ab?" of
           Err e => pretty NONE "ab?" e
         | Ok _ => "Ok") ]
  end

(* ---- buildExpressionParserStrict ---- *)
fun runStrictExprTests () =
  let
    val () = section "strict expression builder"
    open CharExpr
    val show = showWith Int.toString
    val nat = lexeme ((fn s => valOf (Int.fromString s)) <$> takeWhile1 Char.isDigit)
              <?> "number"
    fun pow (a, b) = if b <= 0 then 1 else a * pow (a, b - 1)
    fun bin c f = lexeme (char c) >> return f
    fun un c f = lexeme (char c) >> return f
    val sub = bin #"-" (op - : int * int -> int)
    val add = bin #"+" (op + : int * int -> int)
    val mul = bin #"*" (op * : int * int -> int)
    val power = bin #"^" pow
    val less = bin #"<" (fn (a, b) => if a < b then 1 else 0)

    (* one group that mixes all three associativities *)
    val mixed = [ [ Infix (sub, LeftAssoc), Infix (power, RightAssoc),
                    Infix (less, NonAssoc) ] ]
    val strict = buildExpressionParserStrict mixed nat
    val loose = buildExpressionParser mixed nat
    val () = rows
      [ ("strict: left-associative chain", "Ok 5", show (parse strict "10 - 3 - 2")),
        ("strict: right-associative chain", "Ok 512", show (parse strict "2 ^ 3 ^ 2")),
        ("strict: one non-associative operator", "Ok 1", show (parse strict "1 < 2")),
        ("strict: a single term", "Ok 7", show (parse strict "7")),
        ("strict: right after left is ambiguous",
         at (1, 6) ^ "ambiguous use of a right associative operator",
         show (parse strict "2 - 3^2")),
        ("strict: left after right is ambiguous",
         at (1, 6) ^ "ambiguous use of a left associative operator",
         show (parse strict "2 ^ 3-1")),
        ("strict: chained non-associative operators are ambiguous",
         at (1, 7) ^ "ambiguous use of a non associative operator",
         show (parse strict "1 < 2 <3")),
        ("strict: non after left is ambiguous",
         at (1, 6) ^ "ambiguous use of a non associative operator",
         show (parse strict "3 - 2<1")),
        ("strict: left after non is ambiguous",
         at (1, 6) ^ "ambiguous use of a left associative operator",
         show (parse strict "1 < 2-1")),
        ("strict: right after non is ambiguous",
         at (1, 6) ^ "ambiguous use of a right associative operator",
         show (parse strict "1 < 2^1")),
        ("strict: the ambiguity is reported without eof too",
         at (1, 6) ^ "ambiguous use of a right associative operator",
         show (runParser strict "2 - 3^2")),
        ("strict: missing operand", at (1, 5) ^ "expected number",
         show (parse strict "2 - ")),
        ("strict: missing first term", at (1, 1) ^ "expected number",
         show (parse strict "- 2")),
        (* what buildExpressionParser does with the same table: documented in
           expr.sig, and unchanged *)
        ("loose: left binds tighter than right in a mixed group", "Ok 1",
         show (parse loose "2 - 3 ^ 2")),
        ("loose: right is the outer level of a mixed group", "Ok 4",
         show (parse loose "2 ^ 3 - 1")),
        ("loose: a second non-associative operator is left unread", "Ok 1",
         show (runParser loose "1 < 2 < 3")) ]

    (* groups of one associativity each: both builders agree *)
    fun arith build =
        let
          fun table () = [ [ Infix (power, RightAssoc) ],
                           [ Infix (mul, LeftAssoc) ],
                           [ Infix (add, LeftAssoc), Infix (sub, LeftAssoc) ],
                           [ Infix (less, NonAssoc) ] ]
          fun factor () = nat <|> parens (delay expr)
          and expr () = build (table ()) (delay factor)
        in delay expr end
    val samples = ["7", "1+2*3", "(1+2)*3", "2^3^2", "2*3^2", "10-3-2", "1+2<4", "4<1+2",
                   "2*(3+4)-5", "((1))", "1 +", "", "(1", "1 2", "2^", "*3", "1+2+3+4+5",
                   "8-2*3", " 1", "1<2<3"]
    val () = check "strict = loose on a table with one associativity per group"
               (List.all
                  (fn s =>
                     case (parse (arith buildExpressionParserStrict) s,
                           parse (arith buildExpressionParser) s) of
                         (Ok a, Ok b) => a = b
                       | (Err _, Err _) => true
                       | _ => false)
                  (List.filter (fn s => s <> "1<2<3") samples))
    val () = rows
      [ ("strict: precedence across groups", "Ok 19",
         show (parse (arith buildExpressionParserStrict) "1 + 2 * 3 ^ 2")),
        ("strict: an ambiguity inside parentheses",
         at (1, 5) ^ "ambiguous use of a non associative operator",
         show (parse (arith buildExpressionParserStrict) "(1<2<3)")),
        ("strict: operators of different groups never clash", "Ok 1",
         show (parse (arith buildExpressionParserStrict) "1 - 1 < 2 ^ 2 * 3")) ]

    (* repeated unary operators *)
    val neg = un #"-" (fn x => ~x)
    val succ = un #"#" (fn x => x + 1)
    val dbl = un #"!" (fn x => x * 2)
    val plus3 = un #"?" (fn x => x + 3)
    val unary = [ [ Prefix neg, Prefix succ, Postfix dbl, Postfix plus3 ],
                  [ Infix (add, LeftAssoc) ] ]
    val su = buildExpressionParserStrict unary nat
    val lu = buildExpressionParser unary nat
    val () = rows
      [ ("strict: one prefix operator", "Ok ~5", show (parse su "-5")),
        ("strict: prefix operators repeat", "Ok ~5", show (parse su "---5")),
        ("strict: prefix operators repeat across spaces", "Ok 5", show (parse su "- - 5")),
        ("strict: the prefix nearest the operand applies first", "Ok ~6",
         show (parse su "-#5")),
        ("strict: prefix operators the other way round", "Ok ~4", show (parse su "#-5")),
        ("strict: postfix operators repeat in reading order", "Ok 13",
         show (parse su "5!?")),
        ("strict: postfix operators the other way round", "Ok 16", show (parse su "5?!")),
        ("strict: prefix operators apply before postfix ones", "Ok ~2",
         show (parse su "-5?")),
        ("strict: unary operators on both operands", "Ok 7", show (parse su "-3 + 5!")),
        ("strict: no unary operator at all", "Ok 5", show (parse su "5")),
        ("strict: a prefix operator needs an operand", at (1, 3) ^ "expected number",
         show (parse su "--")),
        ("loose: a second prefix operator is still an error",
         at (1, 3) ^ "expected number", show (parse lu "- - 5")),
        ("loose: one prefix operator", "Ok ~5", show (parse lu "-5")) ]

    (* operators that consume nothing must not loop *)
    val emptyOp = [ [ Infix (return (op + : int * int -> int), LeftAssoc) ] ]
    val digit1 = (fn c => Char.ord c - 48) <$> digit
    val () = rows
      [ ("strict: an operator that reads nothing still ends", "Ok 6",
         show (runParser (buildExpressionParserStrict emptyOp digit1) "123")),
        ("strict: an empty operator and an empty term end at once", "Ok 0",
         show (runParser (buildExpressionParserStrict emptyOp (return 0)) "123")),
        ("strict: an empty table is the term", "Ok 4",
         show (runParser (buildExpressionParserStrict [] digit1) "4")),
        ("strict: an empty group is the term", "Ok 4",
         show (runParser (buildExpressionParserStrict [ [] ] digit1) "4")) ]
  in () end

(* ---- TokenParserFn ---- *)
structure Tok = TokenParserFn
  (val def = { lineComment = "--",
               blockComment = SOME ("{-", "-}"),
               nestedComments = true,
               identStart = fn c => Char.isAlpha c orelse c = #"_",
               identLetter = fn c => Char.isAlphaNum c orelse c = #"_" orelse c = #"'",
               reserved = ["let", "in", "if"],
               opLetter = fn c => CharVector.exists (fn x => x = c) "+-*/=<>!:.",
               reservedOps = ["=", "->"],
               caseSensitive = true })

(* case-insensitive keywords, C-style comments that do not nest *)
structure TokCI = TokenParserFn
  (val def = { lineComment = "//",
               blockComment = SOME ("/*", "*/"),
               nestedComments = false,
               identStart = Char.isAlpha,
               identLetter = Char.isAlphaNum,
               reserved = ["SELECT", "from"],
               opLetter = fn c => CharVector.exists (fn x => x = c) "+-*/=<>",
               reservedOps = [],
               caseSensitive = false })

(* a language with no comments at all *)
structure TokPlain = TokenParserFn
  (val def = { lineComment = "",
               blockComment = NONE,
               nestedComments = false,
               identStart = Char.isAlpha,
               identLetter = Char.isAlpha,
               reserved = [],
               opLetter = fn _ => false,
               reservedOps = [],
               caseSensitive = true })

(* the line-comment marker is a prefix of the block-comment opener (Lua) *)
structure TokLua = TokenParserFn
  (val def = { lineComment = "--",
               blockComment = SOME ("--[[", "]]"),
               nestedComments = false,
               identStart = Char.isAlpha,
               identLetter = Char.isAlphaNum,
               reserved = [],
               opLetter = fn _ => false,
               reservedOps = [],
               caseSensitive = true })

(* both markers are the same text *)
structure TokSame = TokenParserFn
  (val def = { lineComment = "##",
               blockComment = SOME ("##", "##"),
               nestedComments = false,
               identStart = Char.isAlpha,
               identLetter = Char.isAlphaNum,
               reserved = [],
               opLetter = fn _ => false,
               reservedOps = [],
               caseSensitive = true })

fun runTokenParserTests () =
  let
    val () = section "token parser"
    val int = showWith Int.toString
    val chr = showWith (fn c => Int.toString (Char.ord c))
    (* the value and the text left unread *)
    fun rest show p s =
        case runParserRest p s of
            Ok (v, r) => show v ^ "|" ^ CharStream.remaining r
          | Err e => errorToString e
    fun id (s : string) = s

    val () = rows
      [ ("def is the description given", "--", #lineComment Tok.def),
        ("whiteSpace skips spaces and both kinds of comment", "()|x",
         rest showUnit Tok.whiteSpace " \n\t -- line\n {- block -} x"),
        ("whiteSpace on nothing", "()|x", rest showUnit Tok.whiteSpace "x"),
        ("whiteSpace on empty input", "()|", rest showUnit Tok.whiteSpace ""),
        ("a line comment may end the input", "()|", rest showUnit Tok.whiteSpace "-- hi"),
        ("a line comment stops at the newline", "()|x", rest showUnit Tok.whiteSpace "-- hi\nx"),
        ("block comments nest when asked to", "()|x",
         rest showUnit Tok.whiteSpace "{- a {- b -} c -}x"),
        ("block comments do not nest otherwise", "()|c */x",
         rest showUnit TokCI.whiteSpace "/* a /* b */ c */x"),
        ("an empty block comment", "()|x", rest showUnit Tok.whiteSpace "{--}x"),
        ("comments back to back", "()|x", rest showUnit Tok.whiteSpace "{-a-}{-b-}--c\nx"),
        ("a line-comment marker inside a block comment is text", "()|x",
         rest showUnit Tok.whiteSpace "{- -- -}x"),
        ("an unterminated block comment", at (1, 1) ^ "unterminated block comment",
         rest showUnit Tok.whiteSpace "{- never closed"),
        ("an unterminated block comment is reported where it opens",
         at (2, 3) ^ "unterminated block comment",
         rest showUnit Tok.whiteSpace " \n  {- a {- b -} never closed"),
        ("an unterminated nested comment", at (1, 1) ^ "unterminated block comment",
         rest showUnit Tok.whiteSpace "{- {- -}"),
        ("without comment syntax, comment markers are ordinary text", "()|-- x",
         rest showUnit TokPlain.whiteSpace "  -- x"),
        ("a block opener that starts with the line-comment marker", "()|c",
         rest showUnit TokLua.whiteSpace "--[[ a\n b ]] c"),
        ("the line comment still works next to such a block comment", "()|c",
         rest showUnit TokLua.whiteSpace "-- [[ a\n--[[x]]--y\nc"),
        ("such a block comment can be unterminated too",
         at (1, 2) ^ "unterminated block comment",
         rest showUnit TokLua.whiteSpace " --[[ a\n b"),
        ("markers of equal length: the line comment wins", "()|x",
         rest showUnit TokSame.whiteSpace "## a ## b\nx"),
        ("positions stay right across a multi-line comment", "Ok 4:3@9",
         showWith showPosn (runParser (Tok.whiteSpace >> getPosition) "{-\n\n-}\n  x")),
        ("lexeme skips what follows", "a|b", rest showChar (Tok.lexeme (char #"a")) "a {- c -} b"),
        ("lexeme does not skip what comes before", at (1, 1) ^ "expected 'a'",
         rest showChar (Tok.lexeme (char #"a")) " a"),
        ("symbol", "(|x", rest id (Tok.symbol "(") "( -- c\n x"),
        ("symbol does not look at what follows", "let|tuce", rest id (Tok.symbol "let") "lettuce"),

        ("identifier", "foo_1'|bar", rest id Tok.identifier "foo_1' bar"),
        ("identifier of one character", "x|", rest id Tok.identifier "x"),
        ("identifier stops at a non-letter", "x|+y", rest id Tok.identifier "x+y"),
        ("identifier rejects a reserved word",
         at (1, 1) ^ "unexpected reserved word \"let\"", rest id Tok.identifier "let x"),
        ("identifier accepts a word that starts with a reserved word", "lettuce|",
         rest id Tok.identifier "lettuce"),
        ("identifier is case-sensitive by default", "LET|", rest id Tok.identifier "LET"),
        ("identifier needs a start character", at (1, 1) ^ "expected identifier",
         rest id Tok.identifier "1x"),
        ("identifier at end of input", at (1, 1) ^ "expected identifier",
         rest id Tok.identifier ""),
        ("identifier fails without consuming", "err/empty", kind Tok.identifier "let x"),
        (* the two committed failures the signature documents *)
        ("a token before an unterminated comment is a committed failure",
         "err/consumed", kind Tok.identifier "foo {- oops"),
        ("and it is reported as the comment's error",
         at (1, 5) ^ "unterminated block comment", rest id Tok.identifier "foo {- oops"),
        ("charLiteral commits after its opening quote", "err/consumed",
         kind Tok.charLiteral "'ab'"),
        ("charLiteral without an opening quote does not consume", "err/empty",
         kind Tok.charLiteral "ab"),
        ("stringLiteral commits after its opening quote", "err/consumed",
         kind Tok.stringLiteral "\"abc"),
        ("stringLiteral without an opening quote does not consume", "err/empty",
         kind Tok.stringLiteral "abc"),
        ("a numeric escape takes every digit: \\0015 is one character", "Ok 15",
         chr (runParser Tok.charLiteral "'\\0015'")),
        ("identifier is an alternative without try", "KW|x",
         rest id (Tok.identifier <|> (Tok.reserved "let" >> return "KW")) "let x"),
        ("case-insensitive: reserved words in any case",
         at (1, 1) ^ "unexpected reserved word \"Select\"", rest id TokCI.identifier "Select"),
        ("case-insensitive: a lower-case entry too",
         at (1, 1) ^ "unexpected reserved word \"FROM\"", rest id TokCI.identifier "FROM"),
        ("case-insensitive: other names keep their spelling", "Selected|",
         rest id TokCI.identifier "Selected"),

        ("reserved", "()|x", rest showUnit (Tok.reserved "let") "let x"),
        ("reserved at end of input", "()|", rest showUnit (Tok.reserved "let") "let"),
        ("reserved before punctuation", "()|(", rest showUnit (Tok.reserved "let") "let("),
        ("reserved rejects a longer word", at (1, 1) ^ "expected \"let\"",
         rest showUnit (Tok.reserved "let") "lettuce"),
        ("reserved uses the language's identifier characters",
         at (1, 1) ^ "expected \"let\"", rest showUnit (Tok.reserved "let") "let_x"),
        ("CharParsec.keyword accepts that same input", "()|_x",
         rest showUnit (keyword "let") "let_x"),
        ("reserved fails without consuming", "err/empty", kind (Tok.reserved "let") "lettuce"),
        ("reserved is case-sensitive by default", at (1, 1) ^ "expected \"let\"",
         rest showUnit (Tok.reserved "let") "LET x"),
        ("case-insensitive reserved", "()|x", rest showUnit (TokCI.reserved "select") "SeLeCt x"),
        ("reserved works for unlisted names", "()|", rest showUnit (Tok.reserved "where") "where"),

        ("operator", "<=|x", rest id Tok.operator "<= x"),
        ("operator rejects a reserved operator",
         at (1, 1) ^ "unexpected reserved operator \"=\"", rest id Tok.operator "= 1"),
        ("operator accepts a longer one", "==|1", rest id Tok.operator "== 1"),
        ("operator rejects the other reserved operator",
         at (1, 1) ^ "unexpected reserved operator \"->\"", rest id Tok.operator "->"),
        ("operator: longer than a reserved one", "->>|", rest id Tok.operator "->>"),
        ("operator needs an operator character", at (1, 1) ^ "expected operator",
         rest id Tok.operator "x"),
        ("operator fails without consuming", "err/empty", kind Tok.operator "= 1"),
        ("reservedOp", "()|1", rest showUnit (Tok.reservedOp "=") "= 1"),
        ("reservedOp rejects a longer operator", at (1, 1) ^ "expected \"=\"",
         rest showUnit (Tok.reservedOp "=") "== 1"),
        ("reservedOp before a letter", "()|x", rest showUnit (Tok.reservedOp "->") "->x"),
        ("reservedOp fails without consuming", "err/empty", kind (Tok.reservedOp "=") "=="),

        ("decimal", "129|x", rest IntInf.toString Tok.decimal "0129x"),
        ("decimal is not a lexeme", "12| x", rest IntInf.toString Tok.decimal "12 x"),
        ("decimal needs a digit", at (1, 1) ^ "expected digit",
         rest IntInf.toString Tok.decimal "x"),
        ("hexadecimal takes both cases", "255|g", rest IntInf.toString Tok.hexadecimal "fFg"),
        ("hexadecimal needs a digit", at (1, 1) ^ "expected hexadecimal digit",
         rest IntInf.toString Tok.hexadecimal "g"),
        ("octal stops at 8", "15|8", rest IntInf.toString Tok.octal "178"),
        ("octal needs a digit", at (1, 1) ^ "expected octal digit",
         rest IntInf.toString Tok.octal "8"),
        ("natural: zero", "0|", rest IntInf.toString Tok.natural "0"),
        ("natural: leading zeros", "7|", rest IntInf.toString Tok.natural "007"),
        ("natural: hexadecimal", "31|", rest IntInf.toString Tok.natural "0x1F"),
        ("natural: hexadecimal, upper-case prefix", "255|", rest IntInf.toString Tok.natural "0XfF"),
        ("natural: octal", "15|", rest IntInf.toString Tok.natural "0o17"),
        ("natural: octal, upper-case prefix", "7|", rest IntInf.toString Tok.natural "0O7"),
        ("natural: 0x without a digit is just 0", "0|xg", rest IntInf.toString Tok.natural "0xg"),
        ("natural: 0o without a digit is just 0", "0|o8", rest IntInf.toString Tok.natural "0o8"),
        ("natural is a lexeme", "123|x", rest IntInf.toString Tok.natural "123  -- c\n x"),
        ("natural: forty digits", "1234567890123456789012345678901234567890|",
         rest IntInf.toString Tok.natural "1234567890123456789012345678901234567890"),
        ("natural takes no sign", at (1, 1) ^ "expected natural",
         rest IntInf.toString Tok.natural "-1"),
        ("natural at end of input", at (1, 1) ^ "expected natural",
         rest IntInf.toString Tok.natural ""),
        ("integer: negative", "~42|", rest IntInf.toString Tok.integer "-42"),
        ("integer: explicit plus", "42|", rest IntInf.toString Tok.integer "+42"),
        ("integer: no sign", "42|x", rest IntInf.toString Tok.integer "42 x"),
        ("integer: negative hexadecimal", "~16|", rest IntInf.toString Tok.integer "-0x10"),
        ("integer: the sign must touch the number", at (1, 1) ^ "expected integer",
         rest IntInf.toString Tok.integer "- 42"),
        ("integer: one sign only", at (1, 1) ^ "expected integer",
         rest IntInf.toString Tok.integer "--1"),
        ("integer fails without consuming", "err/empty", kind Tok.integer "-x"),

        ("floatText: fraction", "1.5|", rest id Tok.floatText "1.5"),
        ("floatText: exponent", "2e10|", rest id Tok.floatText "2e10"),
        ("floatText: fraction and signed exponent", "6.02E+23|", rest id Tok.floatText "6.02E+23"),
        ("floatText: negative exponent", "1.5e-3|x", rest id Tok.floatText "1.5e-3 x"),
        ("floatText: a whole number is not a float", at (1, 1) ^ "expected float",
         rest id Tok.floatText "42"),
        ("floatText: a dot needs digits after it", at (1, 1) ^ "expected float",
         rest id Tok.floatText "1."),
        ("floatText: digits are needed before the dot", at (1, 1) ^ "expected float",
         rest id Tok.floatText ".5"),
        ("floatText: an exponent needs digits", at (1, 1) ^ "expected float",
         rest id Tok.floatText "1e"),
        ("floatText: a signed exponent needs digits", at (1, 1) ^ "expected float",
         rest id Tok.floatText "1e+"),
        ("floatText: an incomplete exponent is left unread", "1.5|e", rest id Tok.floatText "1.5e"),
        ("floatText: a second dot is left unread", "1.5|.2", rest id Tok.floatText "1.5.2"),
        ("floatText before natural, without try", "F1.5|",
         rest id ((fn s => "F" ^ s) <$> Tok.floatText
                  <|> (fn n => "N" ^ IntInf.toString n) <$> Tok.natural) "1.5"),
        ("natural after a failed floatText, without try", "N15|",
         rest id ((fn s => "F" ^ s) <$> Tok.floatText
                  <|> (fn n => "N" ^ IntInf.toString n) <$> Tok.natural) "15") ]

    (* a hand-built stream whose offset is past the end of its text *)
    val past = { src = "ab", pos = { line = 1, col = 1, off = 5 } }
    fun onPast show p =
        (case CharParsecCore.runParser p past of
             CharParsecCore.Ok v => "Ok " ^ show v
           | CharParsecCore.Err _ => "Err")
        handle Subscript => "Subscript"
    val () = rows
      [ ("whiteSpace on a stream whose offset is past the end", "Ok ()",
         onPast showUnit Tok.whiteSpace),
        ("natural on a stream whose offset is past the end", "Err",
         onPast IntInf.toString Tok.natural),
        ("identifier on a stream past the end", "Err", onPast id Tok.identifier),
        ("floatText on a stream past the end", "Err", onPast id Tok.floatText),
        ("operator on a stream past the end", "Err", onPast id Tok.operator) ]

    (* natural and integer against IntInf's own printers *)
    val values : IntInf.int list =
        [0, 1, 7, 8, 9, 10, 15, 16, 255, 256, 65535, 2147483647, 2147483648,
         4294967296, 9223372036854775807, 9223372036854775808,
         1234567890123456789012345678901234567890]
    val () = check "natural reads back IntInf.toString"
               (List.all (fn v => runParser Tok.natural (IntInf.toString v) = Ok v) values)
    val () = check "natural reads back 0x and IntInf.fmt HEX"
               (List.all (fn v => runParser Tok.natural ("0x" ^ IntInf.fmt StringCvt.HEX v) = Ok v)
                         values)
    val () = check "natural reads back 0o and IntInf.fmt OCT"
               (List.all (fn v => runParser Tok.natural ("0o" ^ IntInf.fmt StringCvt.OCT v) = Ok v)
                         values)
    val () = check "integer reads back a minus sign and IntInf.toString"
               (List.all (fn v => runParser Tok.integer ("-" ^ IntInf.toString v) = Ok (~v))
                         values)

    (* intBounded *)
    val int32 = Tok.intBounded (~2147483648, 2147483647)
    val byte = Tok.intBounded (0, 255)
    fun big r = case r of Ok n => "Ok " ^ IntInf.toString (IntInf.fromInt n)
                        | Err e => errorToString e
    val range = at (1, 1) ^ "integer literal out of range"
    val () = rows
      [ ("intBounded: upper bound", "Ok 2147483647", big (runParser int32 "2147483647")),
        ("intBounded: lower bound", "Ok ~2147483648", big (runParser int32 "-2147483648")),
        ("intBounded: one above", range, big (runParser int32 "2147483648")),
        ("intBounded: one below", range, big (runParser int32 "-2147483649")),
        ("intBounded: far outside", range,
         big (runParser int32 "99999999999999999999999999999999")),
        ("intBounded: zero", "Ok 0", big (runParser int32 "0")),
        ("intBounded (0, 255): 255", "Ok 255", big (runParser byte "255")),
        ("intBounded (0, 255): 256", range, big (runParser byte "256")),
        ("intBounded (0, 255): -1", range, big (runParser byte "-1")),
        ("intBounded (0, 255): hexadecimal", "Ok 255", big (runParser byte "0xFF")),
        ("intBounded: an empty range accepts nothing", range,
         big (runParser (Tok.intBounded (5, 4)) "5")),
        ("intBounded: a single-value range", "Ok 5", big (runParser (Tok.intBounded (5, 5)) "5")),
        ("intBounded: not a number", at (1, 1) ^ "expected integer", big (runParser byte "x")),
        ("intBounded is a lexeme", "7|x", rest Int.toString byte "7 {- c -} x"),
        ("intBounded fails without consuming", "err/empty", kind byte "256"),
        ("intBounded: another parser can take over", "Ok 300",
         big (runParser (byte <|> (IntInf.toInt <$> Tok.natural)) "300")),
        ("intBounded: the error is at the literal, not after it",
         at (1, 5) ^ "integer literal out of range",
         big (runParser (Tok.symbol "x =" >> byte) "x = 256")) ]

    (* character and string literals *)
    val () = rows
      [ ("charLiteral", "Ok 97", chr (runParser Tok.charLiteral "'a'")),
        ("charLiteral is a lexeme", "97|x", rest (Int.toString o Char.ord) Tok.charLiteral "'a' x"),
        ("charLiteral: \\n", "Ok 10", chr (runParser Tok.charLiteral "'\\n'")),
        ("charLiteral: \\'", "Ok 39", chr (runParser Tok.charLiteral "'\\''")),
        ("charLiteral: \\\\", "Ok 92", chr (runParser Tok.charLiteral "'\\\\'")),
        ("charLiteral: a double quote needs no escape", "Ok 34", chr (runParser Tok.charLiteral "'\"'")),
        ("charLiteral: decimal code", "Ok 65", chr (runParser Tok.charLiteral "'\\65'")),
        ("charLiteral: hexadecimal code", "Ok 65", chr (runParser Tok.charLiteral "'\\x41'")),
        ("charLiteral: octal code", "Ok 65", chr (runParser Tok.charLiteral "'\\o101'")),
        ("charLiteral: control character", "Ok 1", chr (runParser Tok.charLiteral "'\\^A'")),
        ("charLiteral: code 0", "Ok 0", chr (runParser Tok.charLiteral "'\\0'")),
        ("charLiteral: code 255", "Ok 255", chr (runParser Tok.charLiteral "'\\255'")),
        ("charLiteral: code 256", at (1, 6) ^ "character code out of range",
         chr (runParser Tok.charLiteral "'\\256'")),
        ("charLiteral: empty", at (1, 2) ^ "expected literal character",
         chr (runParser Tok.charLiteral "''")),
        ("charLiteral: two characters", at (1, 3) ^ "expected end of character",
         chr (runParser Tok.charLiteral "'ab'")),
        ("charLiteral: unknown escape", at (1, 3) ^ "expected escape code",
         chr (runParser Tok.charLiteral "'\\q'")),
        ("charLiteral: bad hexadecimal escape", at (1, 4) ^ "expected hexadecimal digit",
         chr (runParser Tok.charLiteral "'\\xZ'")),
        ("charLiteral: bad control escape", at (1, 4) ^ "expected control character",
         chr (runParser Tok.charLiteral "'\\^a'")),
        ("charLiteral: a raw newline", at (1, 2) ^ "expected literal character",
         chr (runParser Tok.charLiteral "'\n'")),
        ("charLiteral: not a literal", at (1, 1) ^ "expected character",
         chr (runParser Tok.charLiteral "x")),
        ("charLiteral: unterminated", at (1, 3) ^ "expected end of character",
         chr (runParser Tok.charLiteral "'a")),

        ("stringLiteral", "hello|x", rest id Tok.stringLiteral "\"hello\" x"),
        ("stringLiteral: empty", "|", rest id Tok.stringLiteral "\"\""),
        ("stringLiteral: escapes", "a\tb\n\"q\"\\|",
         rest id Tok.stringLiteral "\"a\\tb\\n\\\"q\\\"\\\\\""),
        ("stringLiteral: a single quote needs no escape", "it's|",
         rest id Tok.stringLiteral "\"it's\""),
        ("stringLiteral: a gap is skipped", "abcd|",
         rest id Tok.stringLiteral "\"ab\\  \n  \\cd\""),
        ("stringLiteral: \\& stands for nothing", "12|", rest id Tok.stringLiteral "\"1\\&2\""),
        ("stringLiteral: \\& ends a numeric escape", "{4|",
         rest id Tok.stringLiteral "\"\\123\\&4\""),
        ("stringLiteral: a numeric escape takes every digit",
         at (1, 7) ^ "character code out of range", rest id Tok.stringLiteral "\"\\1234\""),
        ("stringLiteral: comment markers inside are text", "-- {- x|",
         rest id Tok.stringLiteral "\"-- {- x\""),
        ("stringLiteral: unterminated", at (1, 5) ^ "expected end of string",
         rest id Tok.stringLiteral "\"abc"),
        ("stringLiteral: a raw newline", at (1, 4) ^ "expected end of string",
         rest id Tok.stringLiteral "\"ab\ncd\""),
        ("stringLiteral: a gap must close", at (1, 6) ^ "expected end of string gap",
         rest id Tok.stringLiteral "\"a\\  b\""),
        ("stringLiteral: unknown escape", at (1, 3) ^ "expected escape code",
         rest id Tok.stringLiteral "\"\\q\""),
        ("stringLiteral: not a literal", at (1, 1) ^ "expected literal string",
         rest id Tok.stringLiteral "x") ]

    (* every character survives the Basis' own escaping, one at a time *)
    val all = List.tabulate (256, Char.chr)
    val () = check "stringLiteral reads back String.toString for all 256 characters"
               (List.all (fn c => runParser Tok.stringLiteral
                                    ("\"" ^ String.toString (String.str c) ^ "\"")
                                  = Ok (String.str c))
                         all)
    val () = check "charLiteral reads back Char.toString for all characters but the quote"
               (List.all (fn c => c = #"'"
                                  orelse runParser Tok.charLiteral ("'" ^ Char.toString c ^ "'")
                                         = Ok c)
                         all)
    val () = check "stringLiteral reads back a decimal escape for all 256 characters"
               (List.all (fn c => runParser Tok.stringLiteral
                                    ("\"\\" ^ Int.toString (Char.ord c) ^ "\"")
                                  = Ok (String.str c))
                         all)
    val () = check "stringLiteral reads back a hexadecimal escape for all 256 characters"
               (List.all (fn c => runParser Tok.stringLiteral
                                    ("\"\\x" ^ Int.fmt StringCvt.HEX (Char.ord c) ^ "\"")
                                  = Ok (String.str c))
                         all)
    val long = CharVector.tabulate (100000, fn i => Char.chr (97 + i mod 26))
    val () = check "stringLiteral: 100000 characters"
               (runParser Tok.stringLiteral ("\"" ^ long ^ "\"") = Ok long)
    val () = check "whiteSpace: a 100000-character comment"
               (runParser (Tok.whiteSpace >> anyChar) ("{-" ^ long ^ "-}x") = Ok #"x")

    (* punctuation *)
    val nats = Tok.commaSep (IntInf.toInt <$> Tok.natural)
    val () = rows
      [ ("parens and commaSep with comments in between", "[1,2,3]|",
         rest showInts (Tok.parens nats) "( 1 , 2 {- c -} , 3 ) -- end"),
        ("brackets around an empty list", "[]|", rest showInts (Tok.brackets nats) "[ ]"),
        ("braces and semiSep1", "[a,b]|", rest showStrs (Tok.braces (Tok.semiSep1 Tok.identifier))
                                               "{ a; b }"),
        ("angles", "x|", rest id (Tok.angles Tok.identifier) "< x >"),
        ("Tok.semiSep on nothing", "[]|", rest showStrs (Tok.semiSep Tok.identifier) ""),
        ("semiSep1 on nothing", at (1, 1) ^ "expected identifier",
         rest showStrs (Tok.semiSep1 Tok.identifier) ""),
        ("commaSep1", "[1]|", rest showInts (Tok.commaSep1 (IntInf.toInt <$> Tok.natural)) "1"),
        ("semi, comma, colon, dot", ";,:.|",
         rest id (Tok.semi >>= (fn a => Tok.comma >>= (fn b => Tok.colon >>= (fn c =>
                    Tok.dot >>= (fn d => return (a ^ b ^ c ^ d)))))) "; , : ."),
        ("parens: missing close", at (1, 4) ^ "expected \")\"",
         rest showInts (Tok.parens nats) "(1 ") ]

    (* a small language end to end: let-bindings over arithmetic, with the
       expression grammar built by CharExpr from Tok's operators *)
    val () =
      let
        open CharExpr
        fun binop name f = Infix (Tok.reservedOp name >> return f, LeftAssoc)
        fun lookup env x =
            case List.find (fn (y, _) => y = x) env of
                SOME (_, v) => return v
              | NONE => fail ("unbound variable " ^ x)
        fun expr env () =
            (Tok.reserved "let" >> Tok.identifier >>= (fn x =>
               Tok.reservedOp "=" >> delay (expr env) >>= (fn v =>
                 Tok.reserved "in" >> delay (expr ((x, v) :: env)))))
            <|> buildExpressionParserStrict
                  [ [ binop "*" (op * : int * int -> int) ],
                    [ binop "+" (op +), binop "-" (op -) ] ]
                  (delay (atom env))
        and atom env () =
            (IntInf.toInt <$> Tok.natural)
            <|> (Tok.identifier >>= lookup env)
            <|> Tok.parens (delay (expr env))
        val program = Tok.whiteSpace >> (delay (expr []) <* eof)
      in
        rows
        [ ("language: arithmetic with comments", "Ok 15",
           int (runParser program "1 + 2 * {- twice -} (3 + 4) -- end")),
          ("language: let-bindings", "Ok 21",
           int (runParser program "-- header\nlet x = 3 in\nlet y = x + 4 in x * y")),
          ("language: an inner binding shadows", "Ok 2",
           int (runParser program "let x = 1 in let x = 2 in x")),
          ("language: a name starting with a keyword is a name", "Ok 6",
           int (runParser program "let inner = 6 in inner")),
          ("language: a keyword is not a name",
           at (1, 5) ^ "unexpected reserved word \"in\"",
           int (runParser program "let in = 1 in in")),
          ("language: '==' is not '='", at (1, 7) ^ "expected \"=\"",
           int (runParser program "let x == 1 in x")),
          ("language: an error on a later line",
           at (3, 6) ^ "unbound variable z",
           int (runParser program "let x = 1 in\n{- c -}\nx + z")) ]
      end
  in () end

fun run () =
  let
    val pInt = makeExpr ()
    fun evalStr s = runParser pInt s

    (* return / fmap basics *)
    val () = check "return yields value"
                   (okEq (op = : int*int->bool) (runParser (return 7) "", 7))
    val () = check "fmap maps result"
                   (okEq (op =) (runParser ((fn c => Char.ord c) <$> char #"A") "A", 65))

    (* char / string primitives *)
    val () = check "char matches"
                   (okEq (op = : char*char->bool) (runParser (char #"x") "x", #"x"))
    val () = check "char fails on mismatch" (isErr (runParser (char #"x") "y"))
    val () = check "string matches"
                   (okEq (op = : string*string->bool)
                         (runParser (string "let") "let x", "let"))

    (* many / many1 *)
    val () = check "many digits"
                   (okEq (op =) (runParser (implode <$> many digit) "12345", "12345"))
    val () = check "many on empty succeeds with []"
                   (okEq (op =) (runParser (implode <$> many digit) "", ""))
    val () = check "many1 requires at least one" (isErr (runParser (many1 digit) "abc"))

    (* sepBy: comma-separated integers *)
    val csv = sepBy (token integer) (token (char #","))
    val () = check "sepBy parses list"
                   (okEq (op = : int list * int list -> bool)
                         (runParser (spaces >> (csv <* eof)) "1, 2, 3", [1,2,3]))
    val () = check "sepBy parses empty"
                   (okEq (op =) (runParser (spaces >> (csv <* eof)) "", []))

    (* integer with leading sign *)
    val () = check "integer parses negative"
                   (okEq (op =) (runParser integer "~42", ~42))

    (* the arithmetic evaluator: precedence + associativity *)
    val () = check "eval 2+3*4 = 14"
                   (okEq (op =) (evalStr "2+3*4", 14))
    val () = check "eval (2+3)*4 = 20"
                   (okEq (op =) (evalStr "(2+3)*4", 20))
    val () = check "eval left-assoc 10-3-2 = 5"
                   (okEq (op =) (evalStr "10-3-2", 5))
    val () = check "eval whitespace tolerant  ( 1 + 2 ) * 3 = 9"
                   (okEq (op =) (evalStr "  ( 1 + 2 ) * 3 ", 9))
    val () = check "eval nested 2*(3+4*(5-1)) = 38"
                   (okEq (op =) (evalStr "2*(3+4*(5-1))", 38))
    val () = check "eval rejects trailing garbage" (isErr (evalStr "1+2)"))
    val () = check "eval rejects empty" (isErr (evalStr ""))

    (* eof enforcement *)
    val () = check "eof succeeds at end"
                   (okEq (op = : unit*unit->bool) (runParser eof "", ()))
    val () = check "eof fails with leftover" (isErr (runParser eof "x"))

    (* error position: parsing "12+*5" should fail at the '*' (offset 3) *)
    val () = check "error reports furthest position (offset 3 in 12+*5)"
                   (errOff (evalStr "12+*5") = SOME 3)

    (* try / backtracking.
       Our `string` is atomic: it fails without consuming, so `<|>` always
       recovers from it. To demonstrate commit-on-consume we use a parser that
       consumes character-by-character: `char #"l" >> char #"e" >> ...`. *)
    val () = check "atomic string: <|> recovers from failed string"
                   (okEq (op =) (runParser (string "lets" <|> string "letx") "letx", "letx"))

    (* char-sequence commits once it has consumed: matches 'l','e','t' then
       fails at 's' having consumed, so <|> cannot recover. *)
    fun seqStr s =
        let fun go i = if i >= String.size s then return s
                       else char (String.sub (s, i)) >> go (i + 1)
        in go 0 end
    val committed = seqStr "lets" <|> seqStr "letx"
    val () = check "consumed failure commits (no recovery)"
                   (isErr (runParser committed "letx"))
    val () = check "try restores recovery after consumed failure"
                   (okEq (op =) (runParser (try (seqStr "lets") <|> seqStr "letx") "letx",
                                 "letx"))

    (* <?> labels override expected set *)
    val labeled = (digit <?> "a number") 
    val () = check "label appears in error"
                   (case runParser labeled "x" of
                        Err e => List.exists (fn s => s = "a number") (#expected e)
                      | Ok _ => false)

    (* between *)
    val bracketed = between (char #"[") (char #"]") (many1 letter)
    val () = check "between brackets"
                   (okEq (op =) (runParser (implode <$> bracketed) "[abc]", "abc"))

    (* a small consistency batch over the evaluator *)
    val cases = [("7", 7), ("1+1", 2), ("100", 100), ("2*3+4*5", 26),
                 ("((1))", 1), ("8/2/2", 2), ("1+2+3+4+5", 15)]
    val allOk = List.all (fn (s, v) => okEq (op =) (evalStr s, v)) cases
    val () = check "all evaluator sample cases" allOk

    (* ---- token-stream payoff: same combinators over a token list ----
       Demonstrates that the generic core works over a non-char stream. A tiny
       lexer-output token type is parsed with a separate TokenParsec instance.  *)
    val () = runTokenTests ()
    val () = runCombinatorTests ()
    val () = runAliasTests ()
    val () = runLexerTests ()
    val () = runExprTests ()
    val () = runNumericTests ()
    val () = runErrorTextTests ()
    val () = runUncoveredTests ()
    val () = runConsumptionTests ()
    val () = runLawTests ()
    val () = runNoProgressTests ()
    val () = runLargeInputTests ()
    val () = runCoreAdditionTests ()
    val () = runStreamTests ()
    val () = runCharTests ()
    val () = runPrettyTests ()
    val () = runStrictExprTests ()
    val () = runTokenParserTests ()
  in
    Harness.run ()
  end
end
