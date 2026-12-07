-- Prove2me | solution 2 for ManyPts.count_p7_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:13.091499+00:00
-- url     : https://prove2.me/submissions/71c117da-1e16-4328-8844-01fc9226d029

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [1,0,0,0,0,0,1] 7 = 16 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
