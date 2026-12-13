-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:18.586172+00:00
-- url     : https://prove2.me/submissions/95d70801-39a2-44ca-b3d0-b092965c8cb3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_32.hex_04.Def_PinwheelDensity_ExactRange_Cert_m5D8_w25
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W25 = true := by
  first | rfl | decide
