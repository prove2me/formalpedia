-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.021301+00:00
-- url     : https://prove2.me/submissions/e472a252-5931-4d51-9a11-ca6341442b42

import Definitions.hex_09.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW31 = true := by decide +kernel
