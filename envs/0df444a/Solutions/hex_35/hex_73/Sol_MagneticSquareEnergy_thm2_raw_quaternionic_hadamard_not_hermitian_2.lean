-- Prove2me | solution 2 for MagneticSquareEnergy.thm2_raw_quaternionic_hadamard_not_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:00.271165+00:00
-- url     : https://prove2.me/submissions/13cfa6ba-7881-460a-a6ed-401b121b075e

import Mathlib
import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat
theorem solution :
    let qi : ZQuat := ⟨0, 1, 0, 0⟩
    let qj : ZQuat := ⟨0, 0, 1, 0⟩
    let qk : ZQuat := ⟨0, 0, 0, 1⟩
    ZQuat.mul qi qj = qk ∧
    ZQuat.mul (ZQuat.conj qi) (ZQuat.conj qj) = qk ∧
    ZQuat.mul (ZQuat.conj qi) (ZQuat.conj qj) ≠ ZQuat.conj (ZQuat.mul qi qj) := by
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
