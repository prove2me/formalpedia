-- Prove2me | Definitions.hex_b3.hex_d1.Def_AHU_Automata_Regex
-- name    : AHU_Automata_Regex
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:52:32.578212+00:00
-- url     : https://prove2.me/theorems/b3d1169e-35f6-5aa9-be0e-f807a31af9e9
-- title:
--   Regular expressions, their length |α| and regular sets
-- statement:
--   Let $I$ be an alphabet (a finite set of symbols). The **regular expressions** over $I$ and the languages they denote are: $\emptyset$ (the empty set), $\epsilon$ (the set $\{\epsilon\}$), $a$ for $a\in I$ (the set $\{a\}$), and, if $p,q$ denote $P,Q$, $(p+q)$, $(pq)$, $(p^*)$ denoting $P\cup Q$, $PQ$, $P^*$. A language is **regular** (a regular set) if and only if it can be denoted by a regular expression.
--
--   The **length** $|\alpha|$ of a regular expression is the number of symbols in the string $\alpha$; here it is counted without parentheses (each $\emptyset$, $\epsilon$, letter, $+$ and $*$ is one symbol, concatenation is juxtaposition), e.g. $|\epsilon^*|=2$, $|ab^*+c|=5$, $|(a^*b^*)^*|=5$.
--
--   **Formalization Note** Regular expressions are Mathlib's `RegularExpression I` and their languages `RegularExpression.matches'`, which follow clauses 1–4 of p. 319 exactly. The book's length counts the parentheses that are written (footnote, p. 322); `length` counts none, so it is at most the length of any written form of $\alpha$, and a bound $\|S\|\le 2\,\mathrm{length}(\alpha)$ implies the book's $\|S\|\le 2|\alpha|$ (the footnote states this strengthening). It agrees with the book's own counts in the footnote ($|\epsilon^*|=2$) and in Example 9.4 ($|ab^*+c|=5$).
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §9.1, pp. 318–319 and footnote to Theorem 9.2, p. 322

import Mathlib

/-!
Regular expressions, their length and regular sets — Aho, Hopcroft & Ullman, *The Design and
Analysis of Computer Algorithms* (1974), §9.1, p. 318 (alphabets), p. 319 (definition of regular
expressions and regular sets) and the footnote to Theorem 9.2, p. 322 (length).

Regular expressions over an alphabet `I` are Mathlib's `RegularExpression I`: `0` is `∅`, `1` is
`ε`, `char a` is `a`, `p + q` is `(p + q)`, `p * q` is `(pq)` and `star p` is `(p*)`; the language
denoted, `RegularExpression.matches'`, is `∅`, `{ε}`, `{a}`, `P ∪ Q`, `PQ`, `P*` respectively,
exactly the clauses 1–4 of p. 319. An alphabet is a finite set of symbols (p. 318); the theorems
of this chapter put `[Fintype I]` on the alphabet.
-/

namespace AHU.Automata

variable {I : Type}

/-- The length `|α|` of a regular expression (footnote to Theorem 9.2, p. 322): the number of
symbols of `α` written without parentheses.  Each occurrence of `∅`, `ε`, a letter `a`, `+` and `*`
is one symbol; concatenation is written by juxtaposition and contributes no symbol.  For example
`|ε*| = 2`, `|ab* + c| = 5` (Example 9.4, p. 323) and `|(a*b*)*| = 5`.  Every written form of `α`
(with or without some of its parentheses) has at least `length α` symbols. -/
def length : RegularExpression I → ℕ
  | RegularExpression.zero => 1
  | RegularExpression.epsilon => 1
  | RegularExpression.char _ => 1
  | RegularExpression.plus p q => length p + length q + 1
  | RegularExpression.comp p q => length p + length q
  | RegularExpression.star p => length p + 1

/-- A language `L ⊆ I*` is *regular* (a *regular set*) if and only if it can be denoted by a
regular expression over `I` (p. 319). -/
def IsRegular (L : Language I) : Prop :=
  ∃ α : RegularExpression I, α.matches' = L

end AHU.Automata


