-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:46:16.074326+00:00
-- url     : https://prove2.me/submissions/314f4983-e42f-4dbf-9c56-16529909c9c5

import Definitions.hex_a8.hex_11.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W33 = true := by decide +kernel
