-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w146
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:31.867733+00:00
-- url     : https://prove2.me/submissions/f98bc908-6053-41ee-b138-ae113ec6def7

import Definitions.hex_ef.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w146

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW146 = true := by decide +kernel
