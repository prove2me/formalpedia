-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w111
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:01.074537+00:00
-- url     : https://prove2.me/submissions/7cbeae93-039f-4deb-8cfd-942b5de2b1ea

import Definitions.hex_52.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w111

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W111 = true := by decide +kernel
