-- Prove2me | solution 3 for ExactSignedHermitianBrouwer.cert_blowup2_samples_beat_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.253575+00:00
-- url     : https://prove2.me/submissions/067dcc46-743a-4bc8-a2d1-e059b3f003f3

import Mathlib
theorem solution :
    (2 * (3 ^ 3 + 1) = 56 ∧ 3 ^ 2 - 3 + 1 = 7 ∧ 56 - 7 = 49 ∧ 3 * 3 * 2 * 7 = 2 * 63) ∧
    (2 * (5 ^ 3 + 1) = 252 ∧ 5 ^ 2 - 5 + 1 = 21 ∧ 252 - 21 = 231 ∧ 3 * 5 * 4 * 21 = 2 * 630) ∧
    (2 * (7 ^ 3 + 1) = 688 ∧ 7 ^ 2 - 7 + 1 = 43 ∧ 688 - 43 = 645 ∧ 3 * 7 * 6 * 43 = 2 * 2709) ∧
    (2 * (11 ^ 3 + 1) = 2664 ∧ 11 ^ 2 - 11 + 1 = 111 ∧ 2664 - 111 = 2553 ∧ 3 * 11 * 10 * 111 = 2 * 18315) ∧
    ((18315 : Nat) ^ 3 * 8 > 2553 ^ 4) := by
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
