-- Prove2me | solution 1 for Helfgott.bandKernel_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T13:30:39.39241+00:00
-- url     : https://prove2.me/submissions/0bd9b0e4-3f46-461e-8b10-c17e84f59591

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings

open MeasureTheory
open Helfgott

theorem solution {H : ℝ} (hH : 0 ≤ H) (y : ℝ) :
    |bandKernel H y| ≤ H / Real.pi := by
  unfold bandKernel
  rw [abs_mul, abs_of_nonneg (div_nonneg hH Real.pi_pos.le)]
  calc H / Real.pi * |Real.sinc (H * Real.log y)|
      ≤ H / Real.pi * 1 := by
        exact mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (div_nonneg hH Real.pi_pos.le)
    _ = H / Real.pi := by ring



