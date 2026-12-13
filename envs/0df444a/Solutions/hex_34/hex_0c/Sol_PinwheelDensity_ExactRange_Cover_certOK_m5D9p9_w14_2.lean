-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:43.595059+00:00
-- url     : https://prove2.me/submissions/d42f87ea-3a1f-4c78-a311-012b58eb0e40

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f6.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w14
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p9W14 = true := by
  first | rfl | decide
