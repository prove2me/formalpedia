-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.815598+00:00
-- url     : https://prove2.me/submissions/c20b0ff9-46e3-4a61-ac80-1247b81bdedb

import Definitions.hex_98.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W7 = true := by decide +kernel
