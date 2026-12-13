-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.084825+00:00
-- url     : https://prove2.me/submissions/067dc3e4-90d6-42d3-9cd5-7ef2fcd40c72

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_08.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w52
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W52 = true := by
  first | rfl | decide
