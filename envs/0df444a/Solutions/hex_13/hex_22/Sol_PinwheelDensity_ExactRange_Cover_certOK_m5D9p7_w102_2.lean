-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w102
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:12.487815+00:00
-- url     : https://prove2.me/submissions/03d8219d-c027-4683-baca-16ff8975332c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ed.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w102
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W102 = true := by
  first | rfl | decide
