-- Prove2me | solution 2 for CutRankHarsanyiExt.open_problems_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:02.447011+00:00
-- url     : https://prove2.me/submissions/52f55860-2c42-4438-aa82-3d0d46d759b0

import Mathlib
import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi
theorem solution :
    (3 ^ 8 * 12 ^ 4 = 4 ^ 4 * 3 ^ 12) ∧
    (4 ^ 3 * 8 = 4 ^ 4 * 2) ∧
    (3617 > 7 * 510) ∧
    (43867 > 54 * 798) ∧
    (174611 > 529 * 330) ∧
    (3617 * 629 ^ 16 > 510 * 2 * 20922789888000 * 100 ^ 16) ∧
    (174611 * 629 ^ 20 > 330 * 2 * 2432902008176640000 * 100 ^ 20) := by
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
