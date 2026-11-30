-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w160
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:44.068357+00:00
-- url     : https://prove2.me/submissions/69a19d59-4326-4b78-a1bf-093403a9dd59

import Definitions.hex_8f.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w160

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW160 = true := by decide +kernel
