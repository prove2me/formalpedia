-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.332467+00:00
-- url     : https://prove2.me/submissions/a06debb0-828e-4515-92d4-676a2e2ade2e

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d6.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D8_w23
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W23 = true := by
  first | rfl | decide
