-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case1_t_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:37:01.350871+00:00
-- url     : https://prove2.me/submissions/36234d20-7787-4b56-a0bd-152da6eb11d2

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (n r1 r2 : Nat)
    (hr1 : r1 ≤ n - 2) (hr2 : r2 ≤ n - 2) (hsum : r1 + r2 = 2 * n) (hn : 6 ≤ n) :
    False := by
  omega
