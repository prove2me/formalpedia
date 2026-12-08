-- Prove2me | Definitions.hex_fd.hex_33.Def_AHU_Hierarchy_ERegex_encode
-- name    : AHU_Hierarchy_ERegex_encode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:13.711763+00:00
-- url     : https://prove2.me/theorems/fd333490-16bb-5edc-8886-1745e8c67f0a
-- title:
--   Encoding of extended regular expressions over a fixed alphabet (§10.6, as assumed in §11.3–11.4)
-- statement:
--   Expressions over an arbitrary alphabet are encoded over a fixed finite alphabet $\Gamma=\{+,*,\emptyset,\epsilon,(,),\cap,\neg,\#,0,1,\dots,9\}$: the operators, $\emptyset$, $\epsilon$ and parentheses denote themselves, and the $i$th symbol of the alphabet is written $\#w\#$ with $w$ the decimal representation of $i$ (p. 398, with $\cap$ and $\neg$ added for extended expressions; footnote to Theorem 11.2, p. 417). An expression **denotes all strings over its alphabet** if its complement with respect to that alphabet is empty; it **denotes the empty set** if its set is empty.
--
--   **Formalization Note** Symbols are natural numbers; every composite expression is written fully parenthesized, concatenation without a sign: $(R+S)$, $(RS)$, $(R^*)$, $(R\cap S)$, $(\neg R)$, which makes the code injective and prefix-free. The alphabet of an expression (for "all strings" and for complementation) is the set of symbols occurring in it. A pair of expressions is encoded by concatenating the two codes.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Section 10.6, pp. 398–399; Theorem 11.2 footnote, p. 417

import Mathlib
import Definitions.hex_e3.hex_d0.Def_AHU_Hierarchy_ERegex

/-!
Encoding of (extended) regular expressions over an arbitrary alphabet by strings over a fixed
finite alphabet — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974),
§10.6, pp. 398–399 (assumed for Theorem 11.2, footnote p. 417, and used in §11.4).

The book (p. 398): "1. `+`, `*`, `∅`, `ε`, and parentheses denote themselves. 2. The `i`th symbol
of the alphabet `Σ` (in arbitrary order) is denoted `#w#`, where `w` is the decimal representation
of `i`."  For extended expressions the operators `∩` and `¬` are added to that alphabet `Γ`.

Conventions (readings of the book's sketch).
* Expressions are over symbols `0, 1, 2, … : ℕ`; symbol `i` is written `#w#`, `w` the decimal
  representation of `i` (`0` is written `0`).
* Every composite expression is written fully parenthesized, concatenation without an operator
  sign: `(R+S)`, `(RS)`, `(R*)`, `(R∩S)`, `(¬R)`.  The code is injective and prefix-free.
* The alphabet of an expression `R` (with respect to which "all strings" and complementation are
  taken, p. 399) is the set `R.symbols` of symbols occurring in `R`.
* A pair `(R₁, R₂)` (the equivalence problem) is encoded as `encode R₁ ++ encode R₂`, unambiguous
  because the code is prefix-free.
-/

namespace AHU.Hierarchy

/-- The fixed encoding alphabet `Γ = {+, *, ∅, ε, (, ), ∩, ¬, #, 0, 1, …, 9}`. -/
inductive Sym where
  | plus
  | star
  | empty
  | eps
  | lpar
  | rpar
  | inter
  | compl
  | hash
  | digit (d : Fin 10)
  deriving DecidableEq, Fintype

/-- The decimal representation of `i` (most significant digit first; `0` is `0`). -/
def decimal (i : ℕ) : List Sym :=
  ((if i = 0 then [0] else (Nat.digits 10 i).reverse : List ℕ)).map
    (fun d : ℕ => Sym.digit (Fin.ofNat 10 d))

namespace ERegex

/-- The encoding of an expression over symbols `ℕ` as a string over `Γ`. -/
def encode : ERegex ℕ → List Sym
  | zero => [Sym.empty]
  | epsilon => [Sym.eps]
  | char i => Sym.hash :: decimal i ++ [Sym.hash]
  | plus R S => [Sym.lpar] ++ encode R ++ [Sym.plus] ++ encode S ++ [Sym.rpar]
  | comp R S => [Sym.lpar] ++ encode R ++ encode S ++ [Sym.rpar]
  | star R => [Sym.lpar] ++ encode R ++ [Sym.star, Sym.rpar]
  | inter R S => [Sym.lpar] ++ encode R ++ [Sym.inter] ++ encode S ++ [Sym.rpar]
  | compl R => [Sym.lpar, Sym.compl] ++ encode R ++ [Sym.rpar]

/-- The alphabet of `R`: the symbols occurring in `R`. -/
def symbols : ERegex ℕ → Finset ℕ
  | zero => ∅
  | epsilon => ∅
  | char i => {i}
  | plus R S => R.symbols ∪ S.symbols
  | comp R S => R.symbols ∪ S.symbols
  | star R => R.symbols
  | inter R S => R.symbols ∪ S.symbols
  | compl R => R.symbols

/-- `R` denotes all strings over its alphabet (its complement is empty, p. 410). -/
def IsUniversal (R : ERegex ℕ) : Prop :=
  ∀ w : List ℕ, (∀ a ∈ w, a ∈ R.symbols) → w ∈ R.denote (R.symbols : Set ℕ)

/-- `R` denotes the empty set (p. 419). -/
def DenotesEmpty (R : ERegex ℕ) : Prop :=
  R.denote (R.symbols : Set ℕ) = ∅

end ERegex

end AHU.Hierarchy


