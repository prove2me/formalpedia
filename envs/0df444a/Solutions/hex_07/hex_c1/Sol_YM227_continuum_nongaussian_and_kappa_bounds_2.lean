-- Prove2me | solution 2 for YM227.continuum_nongaussian_and_kappa_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:53.589831+00:00
-- url     : https://prove2.me/submissions/ac932af1-5dec-4aa1-90da-ab367e2d1005

import Mathlib
import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227
theorem solution :
    (2 * 16 * 6 : Nat) * 3 = (1 * 9 * 8 : Nat) * 8 ∧
    (8 * (4 + 4) : Nat) < 3 * 22 ∧
    (13 : Nat) < 16 ∧
    (800 : Nat) < 10 * 81 ∧
    (4 : Nat) = 2 * 2 := by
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
