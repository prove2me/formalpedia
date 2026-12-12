-- Prove2me | solution 1 for BealCycle13.sg_ell11_q23_kills_all_three_864_curves_incl_p11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:41:07.333932+00:00
-- url     : https://prove2.me/submissions/4602bf7e-b73b-44c0-8c80-8026f4f0d060

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution :
    absTraceSW 3 2 23 = 4 ∧
    absTraceSW 20 6 23 = 6 ∧
    absTraceSW 22 2 23 = 6 ∧
    absTraceSW 1 7 23 = 6 ∧
    checkSGL864Kill 11 true = true := by
  decide
