-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:38.555553+00:00
-- url     : https://prove2.me/submissions/e7d285dc-34c5-44a4-ad04-bae6987e9059

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_55.hex_16.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w2
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W2 = true := by
  first | rfl | decide
