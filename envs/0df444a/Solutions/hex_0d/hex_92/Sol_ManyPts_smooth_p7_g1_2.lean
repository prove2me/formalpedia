-- Prove2me | solution 2 for ManyPts.smooth_p7_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:21.150249+00:00
-- url     : https://prove2.me/submissions/2fa4e68a-7284-4379-ae0c-8cfae44ec3f7

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [3,0,0,1] [5] [0,3] 7 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
