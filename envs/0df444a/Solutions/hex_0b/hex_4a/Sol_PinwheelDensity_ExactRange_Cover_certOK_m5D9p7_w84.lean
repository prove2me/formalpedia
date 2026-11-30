-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w84
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:48.117164+00:00
-- url     : https://prove2.me/submissions/ba05d65f-87d4-4dcb-8648-7147a7823123

import Definitions.hex_22.hex_04.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w84

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W84 = true := by decide +kernel
