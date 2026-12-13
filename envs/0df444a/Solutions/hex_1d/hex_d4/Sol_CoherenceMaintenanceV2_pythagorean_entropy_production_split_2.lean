-- Prove2me | solution 2 for CoherenceMaintenanceV2.pythagorean_entropy_production_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:17.060966+00:00
-- url     : https://prove2.me/submissions/b4008b06-1c03-4580-b950-ce33f837a8d4

import Mathlib
import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2
theorem solution
    (sigmaTotal cDotLoss sigmaDiag : Int)
    (hSplit : sigmaTotal = cDotLoss + sigmaDiag) :
    sigmaTotal - cDotLoss = sigmaDiag := by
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
