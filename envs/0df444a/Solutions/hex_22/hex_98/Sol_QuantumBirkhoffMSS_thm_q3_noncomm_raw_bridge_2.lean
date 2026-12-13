-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_q3_noncomm_raw_bridge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:20.721964+00:00
-- url     : https://prove2.me/submissions/e8ae6d16-7c38-4bb2-8d0e-7770249871d7

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS
theorem solution :
    mat3Tr (q3A q3H1) = 75 ∧ mat3Tr (q3A q3H2) = 75 ∧ mat3Tr (q3A q3H3) = 75 ∧
    0 < mat3FrobSq (mat3Comm (q3A q3H1) (q3A q3H2)) ∧
    18 * mat3D3 (q3A q3H1) (q3A q3H2) (q3A q3H3) =
      4 * (75 * 75 * 75) +
      3 * 75 * (mat3FrobSq (q3Hs q3H1) + mat3FrobSq (q3Hs q3H2) + mat3FrobSq (q3Hs q3H3)) +
      12 * (mat3Tr (mat3Mul (mat3Mul (q3Hs q3H1) (q3Hs q3H1)) (q3Hs q3H1)) +
            mat3Tr (mat3Mul (mat3Mul (q3Hs q3H2) (q3Hs q3H2)) (q3Hs q3H2)) +
            mat3Tr (mat3Mul (mat3Mul (q3Hs q3H3) (q3Hs q3H3)) (q3Hs q3H3))) := by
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
