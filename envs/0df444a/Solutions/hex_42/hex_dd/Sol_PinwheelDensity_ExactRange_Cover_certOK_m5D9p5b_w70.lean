-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w70
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:32.090589+00:00
-- url     : https://prove2.me/submissions/1cacf848-f720-4170-9cc3-84882c6c247d

import Definitions.hex_0f.hex_25.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w70

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW70 = true := by decide +kernel
