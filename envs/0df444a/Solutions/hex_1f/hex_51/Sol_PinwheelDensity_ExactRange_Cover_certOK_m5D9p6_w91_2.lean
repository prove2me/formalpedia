-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w91
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:06.4305+00:00
-- url     : https://prove2.me/submissions/38a59022-9316-472b-8dcd-d908525c3607

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_78.hex_86.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w91
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W91 = true := by
  first | rfl | decide
