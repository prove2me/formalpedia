-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w56
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:18.101165+00:00
-- url     : https://prove2.me/submissions/2968d887-50ac-42ac-8368-945ab4bf1671

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_95.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D8_w56
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W56 = true := by
  first | rfl | decide
