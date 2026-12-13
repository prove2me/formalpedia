-- Prove2me | solution 2 for SignedBrouwerCore.cert_sharp_rational_constants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:48.843317+00:00
-- url     : https://prove2.me/submissions/e69aac52-b248-47f9-904f-a1f6aa4c23f3

import Mathlib
import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore
theorem solution :
    (3 ^ 3 * 7 ^ 4 < 128 * 8 ^ 3) ∧
    (59 ^ 3 * 128 < 27 * 100 ^ 3) ∧
    (27 * 5 ^ 3 < 128 * 3 ^ 3) ∧
    (27 * 25 * 4 ^ 3 < 128 * 7 ^ 3) ∧
    (2 * 6 * 5 ^ 3 - 6 ^ 4 = 204 ∧ 204 * 25 > 4 * 1250) ∧
    (2 * 156 ^ 3 < 4 * 125 ^ 3) := by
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
