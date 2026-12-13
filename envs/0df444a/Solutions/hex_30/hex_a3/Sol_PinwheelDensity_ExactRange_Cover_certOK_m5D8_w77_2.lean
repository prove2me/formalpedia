-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w77
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:17.423418+00:00
-- url     : https://prove2.me/submissions/5d7d5bc3-b4ab-4406-a7b1-d94597778b74

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c8.hex_66.Def_PinwheelDensity_ExactRange_Cert_m5D8_w77
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W77 = true := by
  first | rfl | decide
