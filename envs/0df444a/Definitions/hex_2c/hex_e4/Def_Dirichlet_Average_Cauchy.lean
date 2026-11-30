-- Prove2me | Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
-- name    : Dirichlet_Average_Cauchy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:46:14.704498+00:00
-- url     : https://prove2.me/theorems/2ce41cce-c94d-4c1b-9fe1-8c52ea2a3790
-- title:
--   Cauchy
-- statement:
--   Definitions and structural lemmas for Cauchy, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
@[expose] public section
noncomputable section CarlsonCauchyAverage
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonCauchyKernel (n : ℕ) (z : ι → ℂ) (u : ι → ℝ) (s : ℂ) : ℂ :=
  (s - carlsonAffineForm z u) ^ (-(n + 1 : ℤ))
def regCarlsonResolvent (n : ℕ) (b z : ι → ℂ) (s : ℂ) : ℂ :=
  regCarlsonDirichletAverage b z (fun w ↦ (s - w) ^ (-(n + 1 : ℤ)))
def regCarlsonCauchyRepresentation
    (b z : ι → ℂ) (c : ℂ) (R : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ *
    ∮ s in C(c, R), regCarlsonResolvent 0 b z s * f s
end DirichletTransform
end CarlsonCauchyAverage


