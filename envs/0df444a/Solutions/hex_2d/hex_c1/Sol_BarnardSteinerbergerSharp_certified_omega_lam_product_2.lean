-- Prove2me | solution 2 for BarnardSteinerbergerSharp.certified_omega_lam_product
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:07.284138+00:00
-- url     : https://prove2.me/submissions/7346596e-be51-48f3-9dca-fa7277d0261d

import Mathlib
theorem solution :
    (26520190685 : Int) * 3770711952 < 10000000000 * 10000000000 ∧
    (10000000000 : Int) * 10000000000 < 26520190686 * 3770711953 := by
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
