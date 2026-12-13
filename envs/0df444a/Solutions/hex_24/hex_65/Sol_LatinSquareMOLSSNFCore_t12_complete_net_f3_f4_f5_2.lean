-- Prove2me | solution 2 for LatinSquareMOLSSNFCore.t12_complete_net_f3_f4_f5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:41.496835+00:00
-- url     : https://prove2.me/submissions/ff9a1e93-2f3c-44d6-953d-b84ece340a4c

import Mathlib
import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore
theorem solution :
    (1 + 7 + 1 = 9 ∧ 8 + 1 = 9) ∧
    (1 + 14 + 1 = 16 ∧ 15 + 1 = 16) ∧
    (1 + 23 + 1 = 25 ∧ 24 + 1 = 25) := by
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
