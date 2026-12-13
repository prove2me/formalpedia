-- Prove2me | solution 2 for YM136Certs.b2_hodge_and_parity_schur_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.773506+00:00
-- url     : https://prove2.me/submissions/da3b72c5-ac65-4311-9d18-2e06c943e741

import Mathlib
theorem solution :
    (11 + 6 + 0 + 7 == 24) = true ∧
    (15 + 17 == 32) = true ∧
    Nat.blt (1 * 1000) (258 * 4) = true ∧
    Nat.blt (258 * 2) (15 * 1000) = true ∧
    (361 - 1 == 360) = true ∧
    (19 * 19 == 361) = true ∧
    (8 * 2 * 2 == 32) = true ∧
    (8 * 3 * 3 == 72) = true := by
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
