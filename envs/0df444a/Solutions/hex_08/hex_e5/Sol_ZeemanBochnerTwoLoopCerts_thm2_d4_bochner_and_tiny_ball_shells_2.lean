-- Prove2me | solution 2 for ZeemanBochnerTwoLoopCerts.thm2_d4_bochner_and_tiny_ball_shells
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.473168+00:00
-- url     : https://prove2.me/submissions/f43d2680-b2e9-40d1-8100-be040fc6866e

import Mathlib
theorem solution :
    Nat.beq (8 + 6 + 8 + 1) 23 = true ∧
    Nat.beq (6 + 8) 14 = true ∧
    Nat.beq (14 * 11) (22 * 7) = true ∧
    Nat.beq (24 + 96) 120 = true ∧
    Nat.beq (2 * 4 + 8 * 1) 16 = true := by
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
