-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w70
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:18.012118+00:00
-- url     : https://prove2.me/submissions/5d6ca71b-a469-441d-acbc-16ad71bb6da4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_37.hex_ab.Def_PinwheelDensity_ExactRange_Cert_m5D8_w70
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W70 = true := by
  first | rfl | decide
