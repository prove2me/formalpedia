-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonContinuation.hasSum_taylor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:17:10.536887+00:00
-- url     : https://prove2.me/submissions/5cadd1d5-3fa3-4170-956e-57d68a2aa686

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Theorems.hex_a9.hex_e0.Thm_DirichletTransform_IsRegCarlsonContinuation_eq_taylor
public import Theorems.hex_a0.hex_de.Thm_DirichletTransform_summable_norm_regCarlsonTaylorSeries

set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonContinuation
theorem _root_.solution {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R))
    {z : ι → ℂ} (hz : ‖fun i => z i - A‖ < R)
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation f z G) (b : ι → ℂ) :
    HasSum (fun n => (iteratedDeriv n f A / n.factorial) *
      regCarlsonR n (fun i => z i - A) b) (G b) := by
  rw [hG.eq_taylor hf hz]
  exact (summable_norm_regCarlsonTaylorSeries hf hz b).of_norm.hasSum
end IsRegCarlsonContinuation
end DirichletTransform
