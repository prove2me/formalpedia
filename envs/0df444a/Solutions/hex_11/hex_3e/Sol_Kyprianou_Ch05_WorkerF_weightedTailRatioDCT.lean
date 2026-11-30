-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.weightedTailRatioDCT
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:35.940803+00:00
-- url     : https://prove2.me/submissions/520f43c3-d66c-4d5d-904a-ca6b3ffb0bf5

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false


/-- Apply dominated convergence with nonnegative integrable weight, monotonicity of the tail and pointwise ratio convergence. -/
theorem solution
    (H w : ℝ → ℝ) (alpha : ℝ)
    (hH : Measurable H) (hAnti : Antitone H)
    (hNonneg : ∀ x, 0 ≤ H x)
    (hPos : ∀ x, 0 ≤ x → 0 < H x)
    (hw : Measurable w) (hwPos : ∀ y, 0 < y → 0 ≤ w y)
    (hwInt : IntegrableOn w (Ioi (0 : ℝ)))
    (hRatio : ∀ y, 0 < y →
      Tendsto (fun x => H (x + y) / H x) atTop
        (nhds (Real.exp (-alpha * y)))) :
    Tendsto (fun x => ∫ y in Ioi (0 : ℝ), w y * (H (x+y) / H x))
      atTop (nhds (∫ y in Ioi (0 : ℝ), w y * Real.exp (-alpha*y))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) w ?_ ?_ hwInt ?_
  · exact Eventually.of_forall fun x => by
      have hs : Measurable (fun y : ℝ => x+y) := measurable_const.add measurable_id
      exact (hw.mul ((hH.comp hs).div_const (H x))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp := hPos x hx
    have hq0 := div_nonneg (hNonneg (x+y)) hp.le
    have hq1 : H (x+y) / H x ≤ 1 := by
      apply (div_le_iff₀ hp).2
      simpa using hAnti (show x ≤ x+y by linarith [mem_Ioi.mp hy])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwPos y hy) hq0)]
    exact mul_le_of_le_one_right (hwPos y hy) hq1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact tendsto_const_nhds.mul (hRatio y hy)

