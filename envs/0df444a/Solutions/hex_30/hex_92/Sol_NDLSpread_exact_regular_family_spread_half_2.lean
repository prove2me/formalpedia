-- Prove2me | solution 2 for NDLSpread.exact_regular_family_spread_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:19.593093+00:00
-- url     : https://prove2.me/submissions/084f7d8f-0a3d-4f93-bfd5-6fe7c1d0d68a

import Mathlib
import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread
theorem solution (m : Int) :
    3 * m + (m + 1) - 1 = 4 * m ∧
    2 * (m + 1) + 2 * m - 2 = 4 * m ∧
    2 * ((5 * m + 1) - (3 * m + 1)) = 4 * m ∧
    3 * (4 * m) - 2 * (m - 1) - 2 * m = (5 * m + 1) + (3 * m + 1) := by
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
