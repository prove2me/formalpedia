-- Prove2me | solution 2 for OV87.pg32_vertex_critical_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.199262+00:00
-- url     : https://prove2.me/submissions/45edc021-8277-40f6-879a-fdd6f7e484ea

import Mathlib
import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    ((coverMask incMask [4, 8, 12] ||| maskBit [0, 2]) == full15) = true ∧
    (((coverMask incMask [0, 2] ||| maskBit [4, 8, 12]) &&& full15Minus0) == full15Minus0) = true := by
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
