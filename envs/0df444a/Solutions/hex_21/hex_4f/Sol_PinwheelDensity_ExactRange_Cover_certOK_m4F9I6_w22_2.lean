-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:35.747598+00:00
-- url     : https://prove2.me/submissions/70f106d8-ee1c-47e9-b2b3-e6b3374f7551

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_72.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w22
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I6W22 = true := by
  first | rfl | decide
