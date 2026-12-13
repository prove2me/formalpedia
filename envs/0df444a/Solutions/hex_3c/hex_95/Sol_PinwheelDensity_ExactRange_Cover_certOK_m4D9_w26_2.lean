-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w26
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:24.432488+00:00
-- url     : https://prove2.me/submissions/c06d2a2c-0cab-4a40-b078-74a3d9df9180

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7c.hex_82.Def_PinwheelDensity_ExactRange_Cert_m4D9_w26
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W26 = true := by
  first | rfl | decide
