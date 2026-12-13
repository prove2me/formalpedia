-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w165
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:37.958225+00:00
-- url     : https://prove2.me/submissions/381d67fa-eb67-4585-a4f5-cb8bc4f2d397

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cc.hex_4f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w165
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW165 = true := by
  first | rfl | decide
