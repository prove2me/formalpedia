-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w75
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.796124+00:00
-- url     : https://prove2.me/submissions/d9e915f1-cfef-4d8c-ac92-2e498939a62f

import Definitions.hex_f5.hex_e9.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w75

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW75 = true := by decide +kernel
