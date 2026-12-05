-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.killed_interval_density_linear_reward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:03:39.048106+00:00
-- url     : https://prove2.me/submissions/3d5ffbbf-4b01-425e-bc30-f19922e3130a

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Set Kyprianou.Ch08.StageB
open scoped Interval

theorem solution (W f : ℝ → ℝ) (r b : ℝ) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hW : ∀ s < 0, W s = 0)
    (hiB : IntervalIntegrable (fun s => f s * W (b - s)) volume 0 b)
    (hiR : IntervalIntegrable (fun s => f s * W (r - s)) volume 0 b) :
    (∫ y in (0 : ℝ)..b, f y * killedIntervalDensity W b r y) =
      W r / W b * (∫ y in (0 : ℝ)..b, f y * W (b - y)) -
        ∫ y in (0 : ℝ)..r, f y * W (r - y) := by
  have hR0 : (∫ y in r..b, f y * W (r - y)) = 0 := by
    rw [intervalIntegral.integral_of_le hrb]
    refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) (fun y hy => ?_)).trans ?_
    ·
      rw [hW _ (sub_neg.mpr hy.1), mul_zero]
    · simp
  have hsplit : (∫ y in (0 : ℝ)..b, f y * W (r - y)) =
      ∫ y in (0 : ℝ)..r, f y * W (r - y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hiR.mono_set (by
          rw [uIcc_of_le hr, uIcc_of_le (hr.trans hrb)]
          exact Icc_subset_Icc_right hrb))
        (hiR.mono_set (by
          rw [uIcc_of_le hrb, uIcc_of_le (hr.trans hrb)]
          exact Icc_subset_Icc_left hr)), hR0, add_zero]
  calc
    _ = ∫ y in (0 : ℝ)..b, W r / W b * (f y * W (b - y)) - f y * W (r - y) := by
      apply intervalIntegral.integral_congr
      intro y _
      unfold killedIntervalDensity
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hiB.const_mul _) hiR,
        intervalIntegral.integral_const_mul, hsplit]
