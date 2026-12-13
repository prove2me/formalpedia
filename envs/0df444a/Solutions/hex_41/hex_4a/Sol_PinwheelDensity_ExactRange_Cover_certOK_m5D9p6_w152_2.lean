-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w152
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:41.965696+00:00
-- url     : https://prove2.me/submissions/5198470b-11ac-4556-a3de-3fe3d5e3fe8c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e4.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w152
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W152 = true := by
  first | rfl | decide
