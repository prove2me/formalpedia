-- Prove2me | solution 3 for OV87.world_record_ratios
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:29.766616+00:00
-- url     : https://prove2.me/submissions/8a4f1bfb-2010-4b43-9c9b-aad0c243fc11

import Mathlib
import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    13 * 4 > 7 * 7 ∧    -- 13/7 > 7/4 (beats OV-86 Fano biplane!)
    7 * 3 > 4 * 5 ∧     -- 7/4 > 5/3 (OV-86 beats Yavari!)
    5 * 2 > 3 * 3 ∧     -- 5/3 > 3/2 (Yavari beats Teschner!)
    13 = 2 * 7 - 1 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
