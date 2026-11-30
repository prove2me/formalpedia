-- Prove2me | Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
-- name    : Dirichlet_Average_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:07:15.475647+00:00
-- url     : https://prove2.me/theorems/22a66a0b-ab56-4509-bf8c-bcb6e163d7e3
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonDirichletAverage
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonAffinePolynomial (z : ι → ℂ) : MvPolynomial ι ℂ :=
  ∑ i, MvPolynomial.C (z i) * MvPolynomial.X i
def carlsonPowerPolynomial (n : ℕ) (z : ι → ℂ) : MvPolynomial ι ℂ :=
  (carlsonAffinePolynomial z) ^ n
def regCarlsonDirichletAverage (b z : ι → ℂ) (f : ℂ → ℂ) : ℂ :=
  regDirichletIntegral b (fun u ↦ f (carlsonAffineForm z u))
def carlsonDirichletAverage (b z : ι → ℂ) (f : ℂ → ℂ) : ℂ :=
  Gamma (∑ i, b i) * regCarlsonDirichletAverage b z f
def carlsonRightHalfPlane : Set ℂ :=
  {w | 0 < w.re}
def HolomorphicOnCarlsonRightHalfPlane (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f carlsonRightHalfPlane
end DirichletTransform
end CarlsonDirichletAverage


