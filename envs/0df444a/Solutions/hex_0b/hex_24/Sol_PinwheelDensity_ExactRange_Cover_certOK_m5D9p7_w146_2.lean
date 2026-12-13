-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w146
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:14.17383+00:00
-- url     : https://prove2.me/submissions/f42d8514-643e-4f73-a81f-077ef1654fd6

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d4.hex_48.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w146
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W146 = true := by
  first | rfl | decide
