-- Prove2me | solution 3 for BinaryTrinomials.T18_c04_c05_composite_factor_sums
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:13.765334+00:00
-- url     : https://prove2.me/submissions/f373e78c-57c1-4ae3-9467-933fbe629644

import Mathlib
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials
theorem solution :
    m_deg 4 = 86 ∧ M_mod 4 = 7 * 37 ∧ 2 + 12 + 72 = m_deg 4 ∧
    m_deg 5 = 342 ∧ M_mod 5 = 13 * 79 ∧ 4 + 26 + 312 = m_deg 5 := by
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
