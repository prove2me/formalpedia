-- Prove2me | solution 1 for BealCycle13.sg_ell131_179_kills_all_three_864_curves_incl_p11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:42:59.818047+00:00
-- url     : https://prove2.me/submissions/42fef097-66e6-40c8-b6c5-68c253a0176f

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution :
    checkSGL864Kill 131 true = true ∧
    checkSGL864Kill 179 false = true ∧
    checkSGL864ABKill 179 true = true := by
  decide
