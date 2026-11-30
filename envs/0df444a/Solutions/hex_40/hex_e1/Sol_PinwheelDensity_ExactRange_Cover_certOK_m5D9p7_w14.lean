-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:54.551658+00:00
-- url     : https://prove2.me/submissions/6b619726-3317-46b5-b19a-a48a28da3ea0

import Definitions.hex_25.hex_72.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W14 = true := by decide +kernel
