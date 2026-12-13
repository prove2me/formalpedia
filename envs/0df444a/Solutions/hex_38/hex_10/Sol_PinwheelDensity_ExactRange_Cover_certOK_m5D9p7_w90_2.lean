-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w90
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:00.950988+00:00
-- url     : https://prove2.me/submissions/9d9a289d-4c7d-4d3a-950a-f96e225634cf

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_05.hex_2d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w90
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W90 = true := by
  first | rfl | decide
