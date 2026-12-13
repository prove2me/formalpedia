-- Prove2me | solution 2 for YM169.thm31_k4_2loop_duality_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.730218+00:00
-- url     : https://prove2.me/submissions/80abb9fa-6582-408c-8f47-967406da55f5

import Mathlib
theorem solution :
    Nat.beq (5 * 2) (4 * 2 + 2) = true ∧
    Nat.beq (3 * 3 + 0) (1 * 3 + 2 * 3) = true ∧
    Nat.beq (15 * (48 - 32 + 3)) 285 = true ∧
    Nat.beq (15 * (32 - 9)) 345 = true ∧
    Nat.beq (2 * 285) (345 + 225) = true ∧
    Nat.beq (3 * 3 * 25 * 2 * 1) (2 * 225) = true := by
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
