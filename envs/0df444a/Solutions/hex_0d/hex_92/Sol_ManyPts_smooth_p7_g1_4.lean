-- Prove2me | solution 4 for ManyPts.smooth_p7_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:20.099079+00:00
-- url     : https://prove2.me/submissions/a8ac7fe9-52cc-4d52-a1cd-b8f9f04da8fc

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [3,0,0,1] [5] [0,3] 7 = true := by
  first | rfl | decide
