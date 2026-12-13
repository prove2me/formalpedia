-- Prove2me | solution 3 for YM170.thm31_watson_bessel_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.945944+00:00
-- url     : https://prove2.me/submissions/1f8484e3-501e-46b5-869a-830116cc572a

import Mathlib
theorem solution :
    Nat.beq (24 * (2 * 0 + 3)) ((0 + 2) * (0 + 3) * (0 + 3) * (0 + 4)) = true ∧
    Nat.beq (2 * (24 * (2 * 1 + 3))) ((1 + 2) * (1 + 3) * (1 + 3) * (1 + 4)) = true ∧
    Nat.beq (1 + 2) 3 = true ∧
    Nat.beq (3 * 16) 48 = true ∧
    Nat.beq (16 * 48) 768 = true ∧
    Nat.beq (15 * 768) 11520 = true := by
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
