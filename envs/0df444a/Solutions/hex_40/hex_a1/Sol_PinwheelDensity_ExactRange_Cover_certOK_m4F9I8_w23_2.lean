-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:51.521936+00:00
-- url     : https://prove2.me/submissions/bc247916-07ff-44e9-a34b-8ba4a9bac096

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7d.hex_91.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w23
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W23 = true := by
  first | rfl | decide
