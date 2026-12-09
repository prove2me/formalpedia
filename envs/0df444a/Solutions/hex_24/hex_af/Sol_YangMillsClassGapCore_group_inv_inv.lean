-- Prove2me | solution 1 for YangMillsClassGapCore.group_inv_inv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:31:18.696885+00:00
-- url     : https://prove2.me/submissions/25a575d7-c697-494b-98fa-21fb8246912f

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_48.hex_14.Thm_YangMillsClassGapCore_group_mul_left_cancel

open YangMillsClassGapCore

theorem solution {G : Type} (grp : GroupOps G) (a : G) :
    grp.inv (grp.inv a) = a := by
  apply group_mul_left_cancel grp (a := grp.inv a)
  rw [grp.mul_right_inv, grp.mul_left_inv]
