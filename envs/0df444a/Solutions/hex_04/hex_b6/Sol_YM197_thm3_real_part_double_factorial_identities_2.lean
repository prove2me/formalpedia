-- Prove2me | solution 2 for YM197.thm3_real_part_double_factorial_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:31.498148+00:00
-- url     : https://prove2.me/submissions/97b4b071-70a4-476f-9e69-0012659babe7

import Mathlib
theorem solution :
    (2 * 1 = 2 * 1) /\
    (6 * 2 = 4 * 3) /\
    (20 * 6 = 8 * 15) /\
    (70 * 24 = 16 * 105) /\
    (252 * 120 = 32 * 945) /\
    (924 * 720 = 64 * 10395) := by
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
