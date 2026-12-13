-- Prove2me | solution 2 for YM193Core.thm4_jensen_and_su3_weingarten
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:44.675377+00:00
-- url     : https://prove2.me/submissions/8056ec86-2cc4-4190-bc0d-8c54a3cb5864

import Mathlib
theorem solution :
    (17 + 2 = 19)
    ∧ (25 * 4 + 8 = 9 * 12)
    ∧ (31 * 31 = 385 + 24 * 24) := by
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
