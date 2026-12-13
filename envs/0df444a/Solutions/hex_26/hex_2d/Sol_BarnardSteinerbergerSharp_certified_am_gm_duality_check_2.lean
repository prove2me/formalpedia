-- Prove2me | solution 2 for BarnardSteinerbergerSharp.certified_am_gm_duality_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.288889+00:00
-- url     : https://prove2.me/submissions/010a0b70-1835-4b02-a835-aed8ca8ea9d1

import Mathlib
theorem solution :
    (4 : Int) * 3770711952 * 2891848214 * 10000000000 >
      8055898500 * 8055898500 * 6720953175 ∧
    (4 : Int) * 3770711953 * 2891848215 * 10000000000 <
      8055898540 * 8055898540 * 6720953174 := by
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
