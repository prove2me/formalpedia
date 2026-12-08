-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_window_triangle
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:48:10.380507+00:00
-- url     : https://prove2.me/submissions/ce7f3424-b378-44f8-8e8a-c54bcf2ea99f

import Theorems.hex_9b.hex_29.Thm_LoeffenRenaud2010_Bridges_volterra_triangle_fubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hW : ContinuousOn W (Ici 0)) :
    (∫ z in (0 : ℝ)..x, ∫ y in (0 : ℝ)..z, W y) =
      ∫ y in (0 : ℝ)..x, (x-y)*W y := by
  simpa only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    using LoeffenRenaud2010.Bridges.volterra_triangle_fubini W (fun _ => 1) x hx hW
      continuousOn_const
