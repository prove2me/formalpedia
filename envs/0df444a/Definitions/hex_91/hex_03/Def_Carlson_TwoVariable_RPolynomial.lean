-- Prove2me | Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
-- name    : Carlson_TwoVariable_RPolynomial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:56:37.151166+00:00
-- url     : https://prove2.me/theorems/91036220-48b8-42a6-905b-77d99160f561
-- title:
--   RPolynomial
-- statement:
--   Definitions and structural lemmas for RPolynomial, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean

module
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Finsupp.LSum
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
@[expose] public section
noncomputable section CarlsonTwoVariable
namespace DirichletTransform.TwoVariable
def carlsonRPolynomialNumerator₂ (n : ℕ) (b₀ b₁ x y : ℂ) : ℂ :=
  ∑ ij ∈ Finset.antidiagonal n,
    (Nat.choose n ij.1 : ℂ) *
      (ascPochhammer ℂ ij.1).eval b₀ *
      (ascPochhammer ℂ ij.2).eval b₁ * x ^ ij.1 * y ^ ij.2
end DirichletTransform.TwoVariable
end CarlsonTwoVariable


