-- Prove2me | solution 2 for YM199.thm5_wv16_three_shell_conservation_and_contraction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:14.680817+00:00
-- url     : https://prove2.me/submissions/552f550f-abc9-42fc-8dde-7ef0f794c7d3

import Mathlib
theorem solution :
    (8 + 112 = 120) /\
    (4 + 28 = 32) /\
    (4 + 28 + 56 = 88) /\
    (32 + 88 = 120) /\
    (681 + 235 + 82 < 1000) := by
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
