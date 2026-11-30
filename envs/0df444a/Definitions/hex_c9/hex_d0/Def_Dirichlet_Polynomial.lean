-- Prove2me | Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
-- name    : Dirichlet_Polynomial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:07:15.267946+00:00
-- url     : https://prove2.me/theorems/c9d09d1a-5de3-53c7-b2c4-521f82c3cdd9
-- title:
--   Polynomial
-- statement:
--   Definitions and structural lemmas for Polynomial, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def mvPochhammer (b : ι → ℂ) (m : ι → ℕ) : ℂ :=
    ∏ i, (ascPochhammer ℂ (m i)).eval (b i)
def regDirichletMonomialTransform (m : ι → ℕ) (b : ι → ℂ) : ℂ :=
  mvPochhammer b m * (Gamma (∑ i, (b i + m i : ℂ)))⁻¹
def regDirichletMvPolynomialTransform (p : MvPolynomial ι ℂ) (b : ι → ℂ) : ℂ :=
  ∑ m ∈ p.support, p.coeff m * regDirichletMonomialTransform m b
end DirichletTransform
end


