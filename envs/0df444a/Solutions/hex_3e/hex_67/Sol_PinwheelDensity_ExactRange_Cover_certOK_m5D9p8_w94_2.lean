-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w94
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:22.886172+00:00
-- url     : https://prove2.me/submissions/b2c421db-fa44-4094-b60b-c76bcdda01d0

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8c.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w94
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W94 = true := by
  first | rfl | decide
