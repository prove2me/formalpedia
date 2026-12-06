-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceBVExponentSlopeAtInfinityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:44:48.425483+00:00
-- url     : https://prove2.me/submissions/b439bed3-b8d0-479e-a6b9-03587a62ce9e

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped Topology

/-- For a bounded-variation Laplace exponent, the pure-jump term divided
by the Laplace parameter vanishes at infinity. The slope is the source upward drift. If the formal jump integral is undefined,
its real Bochner value is zero for all sufficiently large parameters. -/
theorem solution (μ : Measure ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (hψ : ∀ θ ≥ 0,
      ψ θ = d * θ - ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-θ * y)) ∂μ) :
    Tendsto (fun θ => ψ θ / θ) atTop (𝓝 d) := by
  let ν := μ.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun θ y => (1 - Real.exp (-θ * y)) / θ
  let B : ℝ → ℝ := fun y => 1 - Real.exp (-y)
  by_cases hB : Integrable B ν
  swap
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => d) atTop (𝓝 d)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
    have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
    have hn : ¬ Integrable (fun y => 1 - Real.exp (-θ * y)) ν := by
      intro hI
      apply hB
      apply hI.mono'
        (show AEStronglyMeasurable B ν from
          (show Continuous B by dsimp [B]; fun_prop).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have h0 : 0 ≤ 1 - Real.exp (-y) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0.le))
      have hle : Real.exp (-θ * y) ≤ Real.exp (-y) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hθ) hy0.le]
      rw [show B y = 1 - Real.exp (-y) from rfl, Real.norm_of_nonneg h0]
      linarith
    rw [hψ θ hθ0.le]
    change d = (d * θ - ∫ y, (1 - Real.exp (-θ * y)) ∂ν) / θ
    rw [integral_undef hn, sub_zero, mul_div_cancel_right₀ _ hθ0.ne']
  have hD : Tendsto (fun θ => ∫ y, F θ y ∂ν) atTop (𝓝 0) := by
    have hzero : (∫ _ : ℝ, (0 : ℝ) ∂ν) = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (F := F)
      (f := fun _ : ℝ => (0 : ℝ)) B ?_ ?_ hB ?_
    · exact Eventually.of_forall (fun θ =>
        (show Continuous (F θ) by dsimp [F]; fun_prop).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
      have hθinv : θ⁻¹ ≤ (1 : ℝ) := by
        rw [inv_eq_one_div]
        exact (div_le_iff₀ hθ0).2 (by simpa using hθ)
      have hm : θ⁻¹ * (-θ * y) + (1 - θ⁻¹) * 0 = -y := by
        field_simp [hθ0.ne']
        <;> ring
      have hcv := convexOn_exp.2 (mem_univ (-θ*y)) (mem_univ (0 : ℝ))
        (inv_nonneg.mpr hθ0.le) (sub_nonneg.mpr hθinv) (by ring)
      simp only [smul_eq_mul, hm, Real.exp_zero, mul_one] at hcv
      have hE : Real.exp (-θ * y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hθ0.le hy0.le])
      change ‖(1 - Real.exp (-θ * y)) / θ‖ ≤ 1 - Real.exp (-y)
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hE) hθ0.le), div_eq_mul_inv]
      linarith
    · filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have harg : Tendsto (fun θ : ℝ => -θ * y) atTop atBot := by
        have h := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hy0)
        have heq : (fun θ : ℝ => -θ * y) = (fun θ : ℝ => -y * id θ) := by
          funext θ
          simp only [id_eq]
          ring
        rw [heq]
        exact h
      have he : Tendsto (fun θ : ℝ => Real.exp (-θ * y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      change Tendsto (fun θ => (1 - Real.exp (-θ * y)) / θ) atTop (𝓝 0)
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds.sub he).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hLimit : Tendsto (fun θ => d - ∫ y, F θ y ∂ν) atTop (𝓝 d) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hD
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  rw [hψ θ hθ0.le]
  change d - (∫ y, (1 - Real.exp (-θ * y)) / θ ∂ν) =
    (d * θ - ∫ y, (1 - Real.exp (-θ * y)) ∂ν) / θ
  rw [integral_div, sub_div, mul_div_cancel_right₀ _ hθ0.ne']
