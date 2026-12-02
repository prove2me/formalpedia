-- Prove2me | Definitions.hex_33.hex_39.Def_RationalPolynomialSolvability
-- name    : RationalPolynomialSolvability
-- status  : Definition
-- author  : @LG
-- created : 2026-12-02T01:05:28.256443+00:00
-- url     : https://prove2.me/theorems/33392169-f076-5038-8d03-b7f3e67735c3
-- title:
--   Finite syntax and zero sets for rational polynomials
-- statement:
--   This definition bundle represents a multivariate polynomial by a finite syntax tree generated from integer constants, natural-number-indexed variables, addition, and multiplication. It supplies recursive evaluation under total assignments into $\mathbb{Z}$ or $\mathbb{Q}$, predicates asserting the existence of an integer or rational zero, and `DiophantineInQ(S)`: one integer-coefficient polynomial equation with existential rational witnesses, with the parameter fixed at variable index zero, defines a predicate $S$ on $\mathbb{Q}$. The finite syntax represents polynomials in arbitrarily many variables, since each individual tree contains only finitely many variable occurrences.
-- source:
--   Operational finite-syntax encoding for the decision problem in OpenAI, “Hilbert’s tenth problem over the rational numbers,” Theorem 1.1 (2026 preprint): https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-September-24-2026/main.pdf

import Mathlib

namespace RationalPolynomialSolvability

/-- Finite syntax for a multivariate polynomial with integer coefficients.
Variables are indexed by `Nat`; every expression uses only finitely many indices. -/
inductive PolyExpr where
  | const (c : ℤ)
  | var (i : ℕ)
  | add (p q : PolyExpr)
  | mul (p q : PolyExpr)
  deriving DecidableEq, Repr, Encodable

/-- Evaluate a polynomial expression at an integer assignment. -/
def evalInt (ρ : ℕ → ℤ) : PolyExpr → ℤ
  | .const c => c
  | .var i => ρ i
  | .add p q => evalInt ρ p + evalInt ρ q
  | .mul p q => evalInt ρ p * evalInt ρ q

/-- Evaluate a polynomial expression at a rational assignment. -/
def evalRat (ρ : ℕ → ℚ) : PolyExpr → ℚ
  | .const c => (c : ℚ)
  | .var i => ρ i
  | .add p q => evalRat ρ p + evalRat ρ q
  | .mul p q => evalRat ρ p * evalRat ρ q

/-- An integer-coefficient polynomial has an integer zero. -/
def HasIntegerZero (p : PolyExpr) : Prop :=
  ∃ ρ : ℕ → ℤ, evalInt ρ p = 0

/-- An integer-coefficient polynomial has a rational zero. -/
def HasRationalZero (p : PolyExpr) : Prop :=
  ∃ ρ : ℕ → ℚ, evalRat ρ p = 0

/-- A subset of `Q` is Diophantine if membership is expressed by one
integer-coefficient polynomial equation with existential rational witnesses.
The parameter is placed at variable index zero. -/
def DiophantineInQ (S : ℚ → Prop) : Prop :=
  ∃ p : PolyExpr, ∀ q : ℚ,
    S q ↔ ∃ ρ : ℕ → ℚ, ρ 0 = q ∧ evalRat ρ p = 0

end RationalPolynomialSolvability


