-- Prove2me | Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
-- name    : Carlson_RPolynomial_Coefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:48:04.790551+00:00
-- url     : https://prove2.me/theorems/01043522-d2fb-484c-b381-d8ec0e9e658f
-- title:
--   Coefficients
-- statement:
--   Definitions and structural lemmas for Coefficients, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
@[expose] public section
noncomputable section CarlsonRPolynomial
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonRPolynomialNumerator (n : ℕ) (b z : ι → ℂ) : ℂ :=
  ∑ m ∈ (carlsonPowerPolynomial n z).support,
    (m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e) *
      ∏ i, (ascPochhammer ℂ (m i)).eval (b i)
end DirichletTransform
end CarlsonRPolynomial


