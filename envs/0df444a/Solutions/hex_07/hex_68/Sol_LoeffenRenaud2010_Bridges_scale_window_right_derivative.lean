-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_window_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:47:47.128625+00:00
-- url     : https://prove2.me/submissions/14e00a5b-7842-4797-b5ce-9d8d87ffb852

import Theorems.hex_5a.hex_fe.Thm_LoeffenRenaud2010_Bridges_weighted_nonpositive_laplace_right_derivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hW : ContinuousOn W (Ici 0)) (hn : ∀ y ≥ (0 : ℝ), 0 ≤ W y)
    (hm : MonotoneOn W (Ici 0)) :
    HasDerivWithinAt
      (fun θ : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (θ*(-y))*W y)
      (∫ y in (0 : ℝ)..x, (-y)*W y) (Ici 0) 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 x)
  let C := W x + 1
  let w : ℝ → ℝ := fun y => W (max 0 y) / C
  have hC : 0 < C := add_pos_of_nonneg_of_pos (hn x hx) zero_lt_one
  have hwc : Continuous w :=
    (hW.comp_continuous (continuous_const.max continuous_id) fun y => (show (0 : ℝ) ≤ max 0 y from le_max_left 0 y)).div_const _
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = volume (Ioc 0 x) from Measure.restrict_apply_univ _]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have he : ∀ᵐ y ∂μ, y ∈ Ioc (0 : ℝ) x := ae_restrict_mem measurableSet_Ioc
  have hInt : Integrable (fun y : ℝ => w y * (-y)) μ :=
    ((hwc.mul continuous_neg).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := x))).mono_set Ioc_subset_Icc_self
  have H := LoeffenRenaud2010.Bridges.weighted_nonpositive_laplace_right_derivative
    μ (fun y : ℝ => -y) w measurable_id.neg hwc.measurable
    (he.mono fun _ hy => neg_nonpos.mpr hy.1.le)
    (by filter_upwards [he] with y hy
        have hle : W y ≤ W x := hm hy.1.le hx hy.2
        rw [show w y = W y / C by simp [w,max_eq_right hy.1.le]]
        exact ⟨div_nonneg (hn y hy.1.le) hC.le,(div_le_one hC).2 (hle.trans (le_add_of_nonneg_right zero_le_one))⟩)
    hInt
  have HD := H.const_mul C
  have hfun (θ : ℝ) :
      C * (∫ y, w y * Real.exp (θ * (-y)) ∂μ) =
      ∫ y in (0 : ℝ)..x, Real.exp (θ * (-y)) * W y := by
    rw [intervalIntegral.integral_of_le hx, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    dsimp only
    rw [show w y = W y / C by simp [w,max_eq_right hy.1.le], ← mul_assoc, mul_div_cancel₀ _ hC.ne']
    ring
  have hder :
      C * (∫ y, w y * (-y) ∂μ) = ∫ y in (0 : ℝ)..x, (-y) * W y := by
    rw [intervalIntegral.integral_of_le hx, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    dsimp only
    rw [show w y = W y / C by simp [w,max_eq_right hy.1.le], ← mul_assoc, mul_div_cancel₀ _ hC.ne']
    ring
  rw [hder] at HD
  exact (funext hfun) ▸ HD
