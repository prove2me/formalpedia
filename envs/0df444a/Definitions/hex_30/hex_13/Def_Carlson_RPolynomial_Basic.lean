-- Prove2me | Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
-- name    : Carlson_RPolynomial_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:46:07.67772+00:00
-- url     : https://prove2.me/theorems/301363ab-5001-4e3e-800a-59d2e55f2087
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonRPolynomial
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def regCarlsonRPolynomial (n : ℕ) (b z : ι → ℂ) : ℂ :=
  regDirichletMvPolynomialTransform (carlsonPowerPolynomial n z) b
abbrev regCarlsonR (n : ℕ) (z b : ι → ℂ) : ℂ :=
  regCarlsonRPolynomial n b z
end DirichletTransform
end CarlsonRPolynomial


