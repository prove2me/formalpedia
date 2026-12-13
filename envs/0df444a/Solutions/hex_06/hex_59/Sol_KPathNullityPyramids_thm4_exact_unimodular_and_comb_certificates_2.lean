-- Prove2me | solution 2 for KPathNullityPyramids.thm4_exact_unimodular_and_comb_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.906781+00:00
-- url     : https://prove2.me/submissions/720eda9a-5c0b-4b37-83f4-8de14c8ef167

import Mathlib
import Definitions.hex_7c.hex_46.Def_KPathNullityPyramidsCore_82W8A1

open KPathNullityPyramids
theorem solution :
    checkCauchyBinetId 3 = true ∧
    checkCauchyBinetId 5 = true ∧
    checkCauchyBinetId 7 = true ∧
    checkYkSolution 3 = true ∧
    checkYkSolution 5 = true ∧
    checkCombImage 3 = true ∧
    checkCombImage 4 = true ∧
    checkCombImage 5 = true ∧
    checkCombImage 6 = true := by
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
