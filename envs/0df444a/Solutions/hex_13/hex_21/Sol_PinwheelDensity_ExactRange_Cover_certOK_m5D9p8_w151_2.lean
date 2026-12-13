-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:15.206051+00:00
-- url     : https://prove2.me/submissions/00409067-79e9-4359-a394-4c6de8841dea

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_29.hex_75.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w151
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W151 = true := by
  first | rfl | decide
