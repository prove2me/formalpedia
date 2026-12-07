-- Prove2me | solution 1 for Helfgott.etaPlus_gaussian_decay
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T13:36:26.76089+00:00
-- url     : https://prove2.me/submissions/35d047e7-aee6-4e68-ab1b-78fcbc21d971

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_15.hex_2a.Thm_Helfgott_bandLimitedMajorKernel_abs_le

open MeasureTheory
open Helfgott

theorem solution {t : ℝ} (ht : 0 ≤ t) :
    |etaPlus t| ≤ 2400 / Real.pi * t * Real.exp (-(t ^ 2) / 2) := by
  have h := bandLimitedMajorKernel_abs_le (H := 200) (by norm_num) ht
  unfold etaPlus
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
  calc |bandLimitedMajorKernel 200 t| * t * Real.exp (-(t ^ 2) / 2)
      ≤ (12 * 200 / Real.pi) * t * Real.exp (-(t ^ 2) / 2) := by gcongr
    _ = 2400 / Real.pi * t * Real.exp (-(t ^ 2) / 2) := by ring
