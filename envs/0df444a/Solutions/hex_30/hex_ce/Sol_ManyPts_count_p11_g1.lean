-- Prove2me | solution 1 for ManyPts.count_p11_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:21.171973+00:00
-- url     : https://prove2.me/submissions/89846c9b-525f-4150-be8d-cc51356b5fe8

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [3,1,0,1] 11 = 18 := by decide
