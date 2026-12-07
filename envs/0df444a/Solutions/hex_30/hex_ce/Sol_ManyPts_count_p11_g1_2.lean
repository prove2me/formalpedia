-- Prove2me | solution 2 for ManyPts.count_p11_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:51.464483+00:00
-- url     : https://prove2.me/submissions/b33debe7-f9c1-45d6-8016-5df4b4f27fa5

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [3,1,0,1] 11 = 18 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
