-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case2_good_orbits_not_in_2Q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:38:48.801546+00:00
-- url     : https://prove2.me/submissions/c96c5717-d6b3-4221-92de-df1638b9d9c3

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K M : Nat)
    (hM : 2 * K + 2 ≤ M) : K + 1 ≤ M / 2 := by
  omega
