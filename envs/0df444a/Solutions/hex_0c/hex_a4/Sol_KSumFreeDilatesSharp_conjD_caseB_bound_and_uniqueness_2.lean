-- Prove2me | solution 2 for KSumFreeDilatesSharp.conjD_caseB_bound_and_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.725681+00:00
-- url     : https://prove2.me/submissions/5be9199e-746d-4f25-beae-bb9d3ca20f14

import Mathlib
import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp
theorem solution (D aP bP aN bN : Int)
    (haP : D ≤ 3 * aP + aN)
    (haN : D ≤ 3 * aN + aP)
    (hbP : 9 * bP ≤ 2 * D + 3 * aP)
    (hbN : 9 * bN ≤ 2 * D + 3 * aN) :
    9 * ((bP - aP) + (bN - aN)) ≤ D ∧
    (9 * ((bP - aP) + (bN - aN)) = D →
      4 * aP = D ∧ 4 * aN = D ∧ 36 * bP = 11 * D ∧ 36 * bN = 11 * D) := by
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
