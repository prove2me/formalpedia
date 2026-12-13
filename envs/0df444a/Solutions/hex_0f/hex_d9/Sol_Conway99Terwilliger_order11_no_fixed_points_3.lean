-- Prove2me | solution 3 for Conway99Terwilliger.order11_no_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:39.370484+00:00
-- url     : https://prove2.me/submissions/682048ae-59a7-4fd5-9cb4-6f209e811e9c

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    -- |Aut(7 K2)| = 2^7 * 7! = 645120 is not divisible by 11
    (645120 : Nat) % 11 ≠ 0 ∧
    -- m3(chi_0) + 10*a = 54, m_{-4}(chi_0) + 10*b = 44, m3 + m_{-4} = 8 => m3=4, m4=4, tr=10
    (14 + 3 * 4 - 4 * 4 : Int) = 10 := by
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
