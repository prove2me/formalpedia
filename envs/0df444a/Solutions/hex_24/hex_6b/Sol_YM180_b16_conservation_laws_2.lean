-- Prove2me | solution 2 for YM180.b16_conservation_laws
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.115847+00:00
-- url     : https://prove2.me/submissions/9cb00a17-8218-445b-923b-b7f5876ae98d

import Mathlib
theorem solution :
    (4 + 4 = 8) ∧
    (29 + 47 + 9 * 4 = 112) ∧
    (2 + 2 + 0 = 4) ∧
    (21 + 22 + 4 = 47) ∧
    (2 + 6 + 1 = 9) ∧
    (2 + 1 + 1 = 4) ∧
    (25 + 11 + 11 = 47) ∧
    (3 + 3 + 3 = 9) ∧
    (2 + 6 = 8) ∧
    (8 + 80 + 6 * 4 = 112) ∧
    (1 + 7 = 8) ∧
    (3 + 95 + 7 * 2 = 112) := by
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
