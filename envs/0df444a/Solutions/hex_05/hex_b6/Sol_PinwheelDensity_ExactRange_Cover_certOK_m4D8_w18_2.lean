-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:32.140679+00:00
-- url     : https://prove2.me/submissions/120ca689-ebbb-49db-afea-54ad52e7a96c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_be.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m4D8_w18
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W18 = true := by
  first | rfl | decide
