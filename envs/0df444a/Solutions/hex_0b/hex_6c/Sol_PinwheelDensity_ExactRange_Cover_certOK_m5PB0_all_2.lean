-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5PB0_all
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:38.365412+00:00
-- url     : https://prove2.me/submissions/5855d984-d466-45b9-962c-dde4b27e59fa

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d3.hex_02.Def_PinwheelDensity_ExactRange_Cert_m5PB0_all
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5PB0All = true := by
  first | rfl | decide
