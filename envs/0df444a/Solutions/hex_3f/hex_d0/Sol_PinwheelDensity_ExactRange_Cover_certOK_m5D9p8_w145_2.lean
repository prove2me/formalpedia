-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w145
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:23.697579+00:00
-- url     : https://prove2.me/submissions/8ab22f51-bfcb-4bc5-b3e7-9d980310d5c3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_23.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w145
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W145 = true := by
  first | rfl | decide
