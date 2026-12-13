-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:36.885755+00:00
-- url     : https://prove2.me/submissions/f5c29a68-c62a-4dad-8d12-60f6c99c040d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e5.hex_6a.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w2
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I11W2 = true := by
  first | rfl | decide
