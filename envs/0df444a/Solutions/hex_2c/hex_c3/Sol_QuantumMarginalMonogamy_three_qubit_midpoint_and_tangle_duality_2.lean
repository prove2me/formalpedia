-- Prove2me | solution 2 for QuantumMarginalMonogamy.three_qubit_midpoint_and_tangle_duality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:20.729904+00:00
-- url     : https://prove2.me/submissions/cf1aa8de-334e-42e1-bbfb-97db4e62d983

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (qA qB qC cAB2 cAC2 cBC2 caAB2 caAC2 caBC2 tau3 : Int)
    (hCKW_A : qA = cAB2 + cAC2 + tau3)
    (hCKW_B : qB = cAB2 + cBC2 + tau3)
    (hCKW_C : qC = cAC2 + cBC2 + tau3)
    (hGMS_AB : caAB2 = cAB2 + tau3)
    (hGMS_AC : caAC2 = cAC2 + tau3)
    (hGMS_BC : caBC2 = cBC2 + tau3) :
    2 * qA = (cAB2 + cAC2) + (caAB2 + caAC2) ∧
    qA + qB - qC = 2 * cAB2 + tau3 ∧
    qA + qB - qC = cAB2 + caAB2 ∧
    (cAB2 + cAC2 + cBC2) + (caAB2 + caAC2 + caBC2) = qA + qB + qC ∧
    (caAB2 + caAC2 + caBC2) - (cAB2 + cAC2 + cBC2) = 3 * tau3 := by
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
