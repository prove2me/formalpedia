-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:51.019519+00:00
-- url     : https://prove2.me/submissions/2fa997c9-0241-4ff3-b664-fc5c06875ebc

import Definitions.hex_46.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W47 = true := by decide +kernel
