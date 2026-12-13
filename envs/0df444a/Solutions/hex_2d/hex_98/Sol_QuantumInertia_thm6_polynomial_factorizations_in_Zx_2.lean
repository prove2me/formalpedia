-- Prove2me | solution 2 for QuantumInertia.thm6_polynomial_factorizations_in_Zx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.86355+00:00
-- url     : https://prove2.me/submissions/7b701dbd-fedd-4eb8-bacf-eb43876e48df

import Mathlib
import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG
theorem solution :
    listEq intEq
      (polyMul [-1, 2, 1] [-2, 8, -4, -2, 1])
      [2, -12, 18, 2, -9, 0, 1] = true ∧
    listEq intEq
      (polyMul (polyMul [-1, 1] [-1, 2, 1]) [4, -7, 0, 1])
      [4, -19, 25, -2, -10, 1, 1] = true := by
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
