-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:22.487155+00:00
-- url     : https://prove2.me/submissions/593f4c4f-8532-4835-bd50-b427a62fe207

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_aa.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w15
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W15 = true := by
  first | rfl | decide
