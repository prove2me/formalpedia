-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:55.276777+00:00
-- url     : https://prove2.me/submissions/398f34c6-e00d-49b1-a8d4-e4804c868075

import Definitions.hex_5b.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W49 = true := by decide +kernel
