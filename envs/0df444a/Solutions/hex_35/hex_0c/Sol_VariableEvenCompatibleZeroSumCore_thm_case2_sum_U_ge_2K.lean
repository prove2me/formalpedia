-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case2_sum_U_ge_2K
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:37:57.809471+00:00
-- url     : https://prove2.me/submissions/cb9e0433-43ae-47a8-858f-ebf0adf3c759

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K M n r1 O_all O_rest : Nat)
    (hM : 2 * K ≤ M) (hn : 4 * K + 2 * M = n)
    (hr1 : r1 ≤ n) (hO_all : 6 * O_all ≤ 2 * n) (hO_all_even : O_all % 2 = 0)
    (hO_rest : 6 * O_rest ≤ 2 * n - r1) :
    2 * K ≤ (2 * n - 2 * O_all) / 4 ∧ K ≤ (2 * n - r1 - 2 * O_rest) / 4 := by
  exact ⟨by omega, by omega⟩
