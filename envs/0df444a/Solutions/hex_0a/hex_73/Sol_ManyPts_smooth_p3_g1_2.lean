-- Prove2me | solution 2 for ManyPts.smooth_p3_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:12.139219+00:00
-- url     : https://prove2.me/submissions/d270f167-8193-45a1-be97-30eb3ff43eb7

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [1,2,0,1] [0] [2] 3 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
