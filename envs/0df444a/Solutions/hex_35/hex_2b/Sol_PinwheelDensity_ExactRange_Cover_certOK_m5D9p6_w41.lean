-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:24.230139+00:00
-- url     : https://prove2.me/submissions/d12659ad-180f-4ef1-9024-0a8fe4774de0

import Definitions.hex_54.hex_5e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W41 = true := by decide +kernel
