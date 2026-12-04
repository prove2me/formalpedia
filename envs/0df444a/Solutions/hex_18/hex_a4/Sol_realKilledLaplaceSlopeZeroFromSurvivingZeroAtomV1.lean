-- Prove2me | solution 1 for realKilledLaplaceSlopeZeroFromSurvivingZeroAtomV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:52:06.625977+00:00
-- url     : https://prove2.me/submissions/66139ddc-43b3-441e-b1c7-2ff9c5e65551

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A S : Set Ω) (hA : MeasurableSet A) (hS : MeasurableSet S) (hAS : A ⊆ S)
    (hPos : 0 < P A) (Y : Ω → ℝ) (hYm : AEMeasurable Y P)
    (hY : ∀ᵐ w ∂P, 0 ≤ Y w) (hZero : ∀ w ∈ A, Y w = 0)
    (κ : ℝ → ℝ) (hLaw : ∀ q : ℝ, 0 ≤ q →
      (∫ w, S.indicator (fun z => Real.exp (-q * Y z)) w ∂P) = Real.exp (-κ q)) :
    Tendsto (fun q : ℝ => κ q / q) atTop (𝓝 0) := by
  classical
  let c := (P A).toReal
  have hc : 0 < c := ENNReal.toReal_pos hPos.ne' (measure_ne_top P A)
  have hBounds (q : ℝ) (hq : 0 ≤ q) : 0 ≤ κ q ∧ κ q ≤ -Real.log c := by
    let f := S.indicator (fun z => Real.exp (-q * Y z))
    have hm : AEStronglyMeasurable f P :=
      (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hYm)).aestronglyMeasurable.indicator hS
    have hb : ∀ᵐ w ∂P, ‖f w‖ ≤ (1 : ℝ) := by
      filter_upwards [hY] with w hw
      by_cases hs : w ∈ S
      · rw [show f w = Real.exp (-q * Y w) by simp [f,hs],Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw)
      · simp [f,hs]
    have hi : Integrable f P := Integrable.of_bound hm 1 hb
    have hupper : (∫ w, f w ∂P) ≤ 1 := by
      have hu : ∫ w, f w ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
        apply integral_mono_ae hi (integrable_const _)
        filter_upwards [hb] with w hw
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hw)
      simpa using hu
    have hlower : c ≤ ∫ w, f w ∂P := by
      have hiA : Integrable (A.indicator (fun _ => (1:ℝ))) P :=
        (integrable_const _).indicator hA
      have hl : ∫ w, A.indicator (fun _ => (1:ℝ)) w ∂P ≤ ∫ w, f w ∂P := by
        apply integral_mono_ae hiA hi
        filter_upwards with w
        by_cases ha : w ∈ A
        · simp [ha,f,hAS ha,hZero w ha]
        · by_cases hs : w ∈ S <;> simp [ha,hs,f,Real.exp_nonneg]
      simpa [c,integral_indicator hA,measureReal_def] using hl
    change c ≤ (∫ w, S.indicator (fun z => Real.exp (-q * Y z)) w ∂P) at hlower
    change (∫ w, S.indicator (fun z => Real.exp (-q * Y z)) w ∂P) ≤ 1 at hupper
    rw [hLaw q hq] at hlower hupper
    have hlow := Real.exp_le_exp.mp ((Real.exp_log hc).trans_le hlower)
    exact ⟨by linarith [Real.exp_le_one_iff.mp hupper],by linarith⟩
  have hup : Tendsto (fun q : ℝ => -Real.log c / q) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := -Real.log c)).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact div_nonneg (hBounds q hq.le).1 hq.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact div_le_div_of_nonneg_right (hBounds q hq.le).2 hq.le

