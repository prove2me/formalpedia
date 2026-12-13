-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w48
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:00.989911+00:00
-- url     : https://prove2.me/submissions/6a67d4ef-04e9-4251-a0b8-1b2759b2225b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4a.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w48
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W48 = true := by
  first | rfl | decide
