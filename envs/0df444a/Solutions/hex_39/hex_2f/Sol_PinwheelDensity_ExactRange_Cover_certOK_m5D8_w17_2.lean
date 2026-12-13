-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.242994+00:00
-- url     : https://prove2.me/submissions/8740ba82-2311-418c-8583-16de717e91df

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_54.hex_1a.Def_PinwheelDensity_ExactRange_Cert_m5D8_w17
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W17 = true := by
  first | rfl | decide
