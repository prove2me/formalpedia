-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.nonnegativeTiltNegativeSupportContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:44:59.794916+00:00
-- url     : https://prove2.me/submissions/114aa056-5536-46f6-a69a-52a68bff8c8e

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LeftRightNhds

open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

/-- A measurable nonpositive mark and an integrable nonnegative
    weight give a continuous Laplace integral on the nonnegative
    half-line, including its right endpoint zero. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y K : Ω → ℝ) (hY : Measurable Y) (hK : Measurable K)
    (hNeg : ∀ᵐ w ∂P, Y w ≤ 0) (hPos : ∀ᵐ w ∂P, 0 ≤ K w)
    (hI : Integrable K P) :
    ContinuousOn (fun b : ℝ => ∫ w, K w * Real.exp (b*Y w) ∂P) (Ici 0) := by
  intro b hb
  have hNear : ∀ᶠ c : ℝ in 𝓝[Ici 0] b, c ∈ Ici 0 := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence K
  · exact Eventually.of_forall fun c =>
      (hK.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hY))).aestronglyMeasurable
  · filter_upwards [hNear] with c hc
    filter_upwards [hNeg,hPos] with w hy hk
    have he : Real.exp (c*Y w) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc hy)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hk (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right hk he
  · exact hI
  · exact Eventually.of_forall fun w => by
      have ht : Continuous (fun c : ℝ => K w * Real.exp (c*Y w)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
      exact (ht.continuousAt (x := b)).continuousWithinAt
