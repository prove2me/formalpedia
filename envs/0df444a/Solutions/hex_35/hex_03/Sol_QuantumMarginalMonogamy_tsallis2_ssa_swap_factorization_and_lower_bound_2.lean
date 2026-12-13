-- Prove2me | solution 2 for QuantumMarginalMonogamy.tsallis2_ssa_swap_factorization_and_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:56.564327+00:00
-- url     : https://prove2.me/submissions/b34bc72e-0c20-499f-b010-c10248a865b8

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (s pA pB pC pAB pAC pBC pABC : Int)
    (hS_AC_symB : 0 ≤ s - pA + pB - pC - pAB + pAC - pBC + pABC) :
    let I_AC := s - pA - pC + pAC
    let I3 := s - pA - pB - pC + pAB + pAC + pBC - pABC
    let Delta_SSA := pB + pABC - pAB - pBC
    Delta_SSA = I_AC - I3 ∧
    2 * Delta_SSA = (s - pA + pB - pC - pAB + pAC - pBC + pABC) - I3 ∧
    -I3 ≤ 2 * Delta_SSA ∧
    -I_AC ≤ Delta_SSA := by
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
