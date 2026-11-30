-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w164
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.514455+00:00
-- url     : https://prove2.me/submissions/7e0f0931-9a24-425d-9875-9c2c95c9395d

import Definitions.hex_43.hex_64.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w164

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW164 = true := by decide +kernel
