-- Prove2me | solution 2 for CliffordSchurWeyl.thm32_n3_so8_superhaar_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.142224+00:00
-- url     : https://prove2.me/submissions/ac09d242-02d5-4f55-986a-bbd7c35340b2

import Mathlib
import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl
theorem solution :
    (7^6 = 117649) ∧
    ((64 * (794656 - 198865) - 4 * 63 * 117649) * 12005 = 229 * (63 * 60 * 117649)) ∧
    ((40 * (794656 - 3 * 363848 + 2 * 198865) - 4 * 42 * 117649) * 147 = -13 * (1512 * 117649)) ∧
    ((25 * 229 * 147 + 8 * (-13) * 12005) * 21609 = -151 * (33 * 12005 * 147)) := by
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
