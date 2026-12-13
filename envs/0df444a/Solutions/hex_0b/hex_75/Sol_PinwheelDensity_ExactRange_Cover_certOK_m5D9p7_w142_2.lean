-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w142
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:12.358684+00:00
-- url     : https://prove2.me/submissions/27470687-662e-4885-a65f-0093252aef2a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_51.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w142
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W142 = true := by
  first | rfl | decide
