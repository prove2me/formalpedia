-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:01.840982+00:00
-- url     : https://prove2.me/submissions/5c914b86-4e46-4a6d-b177-65b4ff3fc872

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_25.hex_72.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w14
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W14 = true := by
  first | rfl | decide
