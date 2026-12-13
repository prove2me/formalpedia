-- Prove2me | solution 2 for YM170.thm41_b16_q4_krawtchouk_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.364243+00:00
-- url     : https://prove2.me/submissions/fd1bfae9-be07-407d-934e-190d0a5dbb0f

import Mathlib
theorem solution :
    Nat.beq (1 + 12 + 12 + 16) 41 = true ∧
    Nat.beq (4 * 3 + 6 * 2 + 4 * 1 + 1 * 1) 29 = true ∧
    Nat.beq (29 + 4 * 3) (7 * 3 + 4 * 5) = true ∧
    Nat.beq (29 * 29 + 4 * 9 + 7 * 9 + 4 * 25) 1040 = true ∧
    Nat.beq (6 * 5 + 6 * 3 + 2 * 2) 52 = true := by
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
