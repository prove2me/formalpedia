-- Prove2me | solution 3 for MitoAtpModulationCert.atp_mechanism_discriminator_decidability
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:07.190677+00:00
-- url     : https://prove2.me/submissions/f42f3e4a-5fba-41d1-9f91-9f12b0b426f9

import Mathlib
theorem solution :
    100 * 2591 > 176 * 1468 /\
    292 * 2547 < 7455 * 100 /\
    73400 * 100 < 7344000 /\
    1000 * 2 = 2000 := by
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
