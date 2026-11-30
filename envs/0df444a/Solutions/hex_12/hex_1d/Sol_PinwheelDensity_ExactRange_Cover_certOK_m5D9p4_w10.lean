-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:19.733141+00:00
-- url     : https://prove2.me/submissions/72984190-31d4-4aad-b1a4-e120d37b4383

import Definitions.hex_95.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W10 = true := by decide +kernel
