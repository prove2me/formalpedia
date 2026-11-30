-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w163
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:51.056134+00:00
-- url     : https://prove2.me/submissions/f9f22d68-05e2-4573-ae1a-6ed0b64938bc

import Definitions.hex_cb.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w163

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W163 = true := by decide +kernel
