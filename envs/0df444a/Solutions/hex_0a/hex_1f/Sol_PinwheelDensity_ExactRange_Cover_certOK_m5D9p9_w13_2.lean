-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:43.957179+00:00
-- url     : https://prove2.me/submissions/81c353ce-b716-4464-9c07-fcbab86e5874

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c1.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w13
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p9W13 = true := by
  first | rfl | decide
