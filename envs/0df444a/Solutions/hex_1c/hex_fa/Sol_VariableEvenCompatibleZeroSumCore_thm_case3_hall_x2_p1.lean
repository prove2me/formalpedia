-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_p1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:40:44.608486+00:00
-- url     : https://prove2.me/submissions/57d311ac-032e-4ece-bf23-7ef2bb3b93d2

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K d1 d2 : Nat)
    (hK : 4 ≤ K) (hd1 : d1 ≤ K - 3) (hd2 : d2 ≤ K - 3) :
    d1 + d2 ≤ (2 * K - 3) - 3 := by
  omega
