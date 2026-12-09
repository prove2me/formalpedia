-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_i_ge2_M_ge7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:34:22.754255+00:00
-- url     : https://prove2.me/submissions/d84ba063-30d6-4458-b87e-1aa929f28e5a

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (Mtot d1 di d_partner sum_other : Nat)
    (hM : 7 ≤ Mtot) (hord1 : di ≤ d1) (hord2 : d_partner ≤ di)
    (hd1_in : d1 ≤ sum_other) (htot : di + d_partner + sum_other = Mtot) :
    3 ≤ sum_other := by
  omega
