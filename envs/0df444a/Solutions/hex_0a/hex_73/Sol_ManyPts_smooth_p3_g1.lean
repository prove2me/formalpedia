-- Prove2me | solution 1 for ManyPts.smooth_p3_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:46:52.856495+00:00
-- url     : https://prove2.me/submissions/3aff13c2-6a27-4af6-bcf5-e90505400208

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [1,2,0,1] [0] [2] 3 = true := by decide
