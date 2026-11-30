-- Prove2me | solution 1 for DirichletTransform.isRegCarlsonSContinuation_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:06:19.258407+00:00
-- url     : https://prove2.me/submissions/3ad9e8aa-5dda-4ff7-a629-e35929643140

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_7c.hex_73.Thm_DirichletTransform_regCarlsonSSeries_eq_regCarlsonSIntegral
public import Theorems.hex_a3.hex_b1.Thm_DirichletTransform_analyticOnNhd_regCarlsonSSeries

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ) :
    IsRegCarlsonSContinuation z (regCarlsonSSeries z) := by
  refine ⟨analyticOnNhd_regCarlsonSSeries z, ?_⟩
  intro b hb
  exact regCarlsonSSeries_eq_regCarlsonSIntegral z hb
end DirichletTransform
