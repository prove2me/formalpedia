-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w203
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:32:52.429858+00:00
-- url     : https://prove2.me/submissions/29131482-ecdb-428f-90dc-54053e098dd2

import Definitions.hex_2b.hex_a0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w203

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W203 = true := by decide +kernel
