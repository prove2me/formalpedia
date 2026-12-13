-- Prove2me | solution 2 for MitoPolaritonChannelCapacityCert.plob_3db_antidegradable_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:51.703981+00:00
-- url     : https://prove2.me/submissions/3c5a4f9c-aeac-48c4-bceb-08c63983ebe1

import Mathlib
theorem solution (e D : Int) (hD : 0 < D) :
    (2 * e <= D -> e <= D - e) /\
    (D < 2 * e -> D - e < e) := by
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
