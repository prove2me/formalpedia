-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w149
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:42.372706+00:00
-- url     : https://prove2.me/submissions/70cda225-e31f-415c-9eb3-e7bdb59934a8

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_78.hex_59.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w149
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W149 = true := by
  first | rfl | decide
