-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w124
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:23.654897+00:00
-- url     : https://prove2.me/submissions/a005ae32-c454-45ea-9f0c-a5c96af5b868

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ce.hex_22.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w124
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W124 = true := by
  first | rfl | decide
