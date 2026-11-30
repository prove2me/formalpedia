-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:38:41.142522+00:00
-- url     : https://prove2.me/submissions/88a320f6-de86-4479-bff6-eb86322f9edd

import Definitions.hex_c5.hex_88.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W7 = true := by decide +kernel
