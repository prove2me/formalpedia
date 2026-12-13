-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w209
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:16.095757+00:00
-- url     : https://prove2.me/submissions/cd67ec0f-66ee-4959-b43f-686e6208b1e7

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f4.hex_e9.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w209
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W209 = true := by
  first | rfl | decide
