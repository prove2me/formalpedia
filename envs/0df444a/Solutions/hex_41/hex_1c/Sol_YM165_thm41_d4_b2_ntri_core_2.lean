-- Prove2me | solution 2 for YM165.thm41_d4_b2_ntri_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.454542+00:00
-- url     : https://prove2.me/submissions/da7dbf51-f31d-4438-a506-83aabc75ffc1

import Mathlib
theorem solution :
    Nat.beq (24 + 96) 120 = true ∧
    Nat.beq (96 * 5) (120 * 4) = true ∧
    Nat.beq (48 + 96 + 96 + 24) 264 = true ∧
    Nat.beq (96 + 2 * 96 + 4 * 24) 384 = true ∧
    Nat.beq (384 * 11) (264 * 16) = true ∧
    Nat.beq (264 - 48) 216 = true ∧
    Nat.beq (384 * 9) (216 * 16) = true := by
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
