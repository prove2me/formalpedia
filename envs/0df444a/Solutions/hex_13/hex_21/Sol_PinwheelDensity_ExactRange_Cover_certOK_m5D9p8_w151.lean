-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w151
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:01.095776+00:00
-- url     : https://prove2.me/submissions/7f852558-a83f-428d-9677-432a639626c7

import Definitions.hex_29.hex_75.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w151

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W151 = true := by decide +kernel
