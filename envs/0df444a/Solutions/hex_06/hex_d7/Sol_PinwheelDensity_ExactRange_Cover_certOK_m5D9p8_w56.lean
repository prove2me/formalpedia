-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:38.531444+00:00
-- url     : https://prove2.me/submissions/7353f96d-dd89-4805-b516-1129b7d74cc9

import Definitions.hex_49.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w56

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W56 = true := by decide +kernel
