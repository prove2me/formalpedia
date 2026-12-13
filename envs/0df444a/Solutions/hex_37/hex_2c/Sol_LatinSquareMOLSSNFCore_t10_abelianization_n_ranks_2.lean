-- Prove2me | solution 2 for LatinSquareMOLSSNFCore.t10_abelianization_n_ranks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:33.095884+00:00
-- url     : https://prove2.me/submissions/a2f71b43-b806-4071-8035-ced3e391ec0f

import Mathlib
import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore
theorem solution :
    (3 * 4 - 2 - 1 = 9) ∧
    (3 * 4 - 2 - 2 = 8) ∧
    (3 * 6 - 2 - 1 = 15) ∧
    (3 * 8 - 2 - 2 = 20) := by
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
