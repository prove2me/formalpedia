-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:13.69674+00:00
-- url     : https://prove2.me/submissions/5d411b0d-57d0-4ed7-91a7-fcb3b3dc7293

import Definitions.hex_e1.hex_42.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W23 = true := by decide +kernel
