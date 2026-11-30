-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w93
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:37.637403+00:00
-- url     : https://prove2.me/submissions/22318ad2-913c-4a76-adc6-b87fe807ee83

import Definitions.hex_86.hex_0a.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w93

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW93 = true := by decide +kernel
