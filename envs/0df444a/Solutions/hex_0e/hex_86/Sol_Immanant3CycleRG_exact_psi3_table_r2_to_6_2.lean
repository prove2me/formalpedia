-- Prove2me | solution 2 for Immanant3CycleRG.exact_psi3_table_r2_to_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.933976+00:00
-- url     : https://prove2.me/submissions/89e67617-c098-4aa7-8168-499bfd71b6d3

import Mathlib
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG
theorem solution :
    (tri 2 = 3  ∧ 3 * 2 / 3 = 2   ∧ 2 * tri 2 - 4 = 2) ∧
    (tri 3 = 6  ∧ 6 * 5 / 3 = 10  ∧ 2 * tri 3 - 4 = 8) ∧
    (tri 4 = 10 ∧ 10 * 9 / 3 = 30 ∧ 2 * tri 4 - 4 = 16) ∧
    (tri 5 = 15 ∧ 15 * 14 / 3 = 70 ∧ 2 * tri 5 - 4 = 26) ∧
    (tri 6 = 21 ∧ 21 * 20 / 3 = 140 ∧ 2 * tri 6 - 4 = 38) := by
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
