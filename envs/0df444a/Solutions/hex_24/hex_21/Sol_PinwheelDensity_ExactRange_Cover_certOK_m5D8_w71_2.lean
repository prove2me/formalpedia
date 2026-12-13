-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w71
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:15.982488+00:00
-- url     : https://prove2.me/submissions/ec492530-542a-4ba2-a5d3-a50c5bdd6a4f

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_30.hex_d6.Def_PinwheelDensity_ExactRange_Cert_m5D8_w71
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W71 = true := by
  first | rfl | decide
