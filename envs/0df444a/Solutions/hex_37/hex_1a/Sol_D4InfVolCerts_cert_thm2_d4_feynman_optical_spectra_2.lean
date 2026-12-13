-- Prove2me | solution 2 for D4InfVolCerts.cert_thm2_d4_feynman_optical_spectra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.673748+00:00
-- url     : https://prove2.me/submissions/915ef2c9-652f-41c5-a869-d87d25684f38

import Mathlib
theorem solution :
    (8 * 18 = 144) ∧
    (4 + 3 * 6 + 3 * 12 + 5 * 18 = 148) ∧
    (16 + 3 * (10 * 12 + 24) = 3 * 144 + 16) ∧
    (14 + 3 * (27 + 3 * 9 + 2 * 12 + 3 * 15 + 21) = 3 * 144 + 14) ∧
    (Nat.blt (9 * 9) (9 * 17) = true) := by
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
