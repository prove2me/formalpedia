-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:17.023614+00:00
-- url     : https://prove2.me/submissions/ff24b43a-e7a2-476f-b2c1-79263e59f8bb

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0d.hex_1d.Def_PinwheelDensity_ExactRange_Cert_m5D8_w12
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W12 = true := by
  first | rfl | decide
