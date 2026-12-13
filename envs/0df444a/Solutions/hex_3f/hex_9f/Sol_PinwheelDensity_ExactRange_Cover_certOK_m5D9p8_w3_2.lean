-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:37.181205+00:00
-- url     : https://prove2.me/submissions/1c8e3aa7-55e6-4957-992a-cd2896ebc51c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_59.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w3
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W3 = true := by
  first | rfl | decide
