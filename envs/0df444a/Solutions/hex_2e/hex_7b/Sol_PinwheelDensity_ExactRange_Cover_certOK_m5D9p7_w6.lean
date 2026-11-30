-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:41.679997+00:00
-- url     : https://prove2.me/submissions/4541cb29-05a4-4bab-aea7-5230fb11a613

import Definitions.hex_e7.hex_b8.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W6 = true := by decide +kernel
