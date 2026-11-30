-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:34:08.330607+00:00
-- url     : https://prove2.me/submissions/fa4c6b71-8cf6-407e-b3d1-114784967a03

import Definitions.hex_04.hex_33.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w56

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW56 = true := by decide +kernel
