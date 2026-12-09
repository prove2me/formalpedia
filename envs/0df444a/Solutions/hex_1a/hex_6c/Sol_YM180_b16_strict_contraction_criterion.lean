-- Prove2me | solution 1 for YM180.b16_strict_contraction_criterion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:42:10.895594+00:00
-- url     : https://prove2.me/submissions/8099123b-2ce1-44ad-97b4-820bbeb716f5

import Theorems.hex_1b.hex_03.Thm_YM180_lt_sub_of_add_lt_c

open YM180

theorem solution (cs cd th42 D : Nat)
    (h_tot : (4 * cs + 47 * cd + 9 * th42) + (4 * cs + 29 * cd) < D) :
    4 * cs + 47 * cd + 9 * th42 < D - (4 * cs + 29 * cd) := by
  exact lt_sub_of_add_lt_c h_tot
