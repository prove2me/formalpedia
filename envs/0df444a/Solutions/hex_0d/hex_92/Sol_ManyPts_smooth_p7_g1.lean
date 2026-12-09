-- Prove2me | solution 1 for ManyPts.smooth_p7_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:13.227236+00:00
-- url     : https://prove2.me/submissions/4c1e6533-df36-48fb-9451-0cf6863aa689

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [3,0,0,1] [5] [0,3] 7 = true := by decide
