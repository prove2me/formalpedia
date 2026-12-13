-- Prove2me | solution 2 for EvenKPathQuadratic.thm4_exact_staircase_and_signflip_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.412962+00:00
-- url     : https://prove2.me/submissions/3d08194c-d66b-4541-9d7b-7e2621c7eead

import Mathlib
import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S

open EvenKPathQuadratic
theorem solution :
    checkStaircase 2 1 = true ∧
    checkStaircase 2 2 = true ∧
    checkStaircase 4 1 = true ∧
    checkStaircase 4 2 = true ∧
    checkStaircase 6 1 = true ∧
    checkSignFlip 2 = true ∧
    checkSignFlip 4 = true ∧
    checkSignFlip 6 = true := by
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
