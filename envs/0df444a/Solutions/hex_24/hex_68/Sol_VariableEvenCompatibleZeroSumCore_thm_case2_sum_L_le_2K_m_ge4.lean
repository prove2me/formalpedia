-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case2_sum_L_le_2K_m_ge4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:38:32.197156+00:00
-- url     : https://prove2.me/submissions/76142a86-a464-488d-9841-ece76a2bbcc4

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K M mS sum_S : Nat)
    (hM : 2 ≤ M) (hmS : 4 ≤ mS)
    (hhi : sum_S ≤ 8 * K + 4 * M) :
    sum_S + 2 * mS ≤ 8 * K + 2 * mS * M := by
  have hmul : (mS - 2) * 2 ≤ (mS - 2) * M := Nat.mul_le_mul_left (mS - 2) hM
  have hexp : (mS - 2) * M + 2 * M = mS * M := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have h2m : 2 * mS * M = 2 * (mS * M) := Nat.mul_assoc 2 mS M
  omega
