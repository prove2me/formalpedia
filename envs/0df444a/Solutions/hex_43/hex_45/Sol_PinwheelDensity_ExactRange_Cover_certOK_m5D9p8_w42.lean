-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:03.555135+00:00
-- url     : https://prove2.me/submissions/58629ee1-1070-4c72-b520-49467046e26c

import Definitions.hex_63.hex_02.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W42 = true := by decide +kernel
