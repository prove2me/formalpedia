-- Prove2me | solution 4 for ManyPts.smooth_p3_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:20.097413+00:00
-- url     : https://prove2.me/submissions/c01deac1-e482-43bd-a28c-c00e606b7117

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [1,2,0,1] [0] [2] 3 = true := by
  first | rfl | decide
