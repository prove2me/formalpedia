-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.09366+00:00
-- url     : https://prove2.me/submissions/caf516b8-a208-447c-a157-1b8ab2ca6a60

import Definitions.hex_4f.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W30 = true := by decide +kernel
