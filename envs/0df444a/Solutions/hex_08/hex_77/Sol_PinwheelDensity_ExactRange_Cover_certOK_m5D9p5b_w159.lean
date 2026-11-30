-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w159
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.488134+00:00
-- url     : https://prove2.me/submissions/d5470e1e-95ef-4a98-bdb8-be398d376cea

import Definitions.hex_29.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w159

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW159 = true := by decide +kernel
