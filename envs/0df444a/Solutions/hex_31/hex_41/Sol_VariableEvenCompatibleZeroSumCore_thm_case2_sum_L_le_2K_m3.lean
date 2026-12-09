-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case2_sum_L_le_2K_m3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:38:15.035045+00:00
-- url     : https://prove2.me/submissions/80b99973-c021-401b-95af-3253783a540a

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K M sum_S : Nat)
    (hM : 2 * K ≤ M)
    (hlo : 3 * (2 * M + 2) ≤ sum_S) (hhi : sum_S ≤ 8 * K + 4 * M) :
    3 ≤ M ∧ sum_S + 6 ≤ 8 * K + 6 * M := by
  exact ⟨by omega, by omega⟩
