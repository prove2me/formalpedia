-- Prove2me | solution 1 for BealCycle13.sg_ell23_41_53_kills_all_three_864_curves_incl_p11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:41:24.167125+00:00
-- url     : https://prove2.me/submissions/d274dec4-768a-4298-8f94-ed1a3b2b6e67

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution :
    checkSGL864Kill 23 true = true ∧
    checkSGL864Kill 41 true = true ∧
    checkSGL864Kill 53 false = true ∧
    checkSGL864ABKill 53 true = true := by
  decide
