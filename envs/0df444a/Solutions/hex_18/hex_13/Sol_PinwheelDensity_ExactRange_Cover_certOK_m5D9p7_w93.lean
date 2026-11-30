-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w93
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.403532+00:00
-- url     : https://prove2.me/submissions/10aad509-b0c1-4ab2-8c95-81b5037bf94c

import Definitions.hex_09.hex_ae.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w93

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W93 = true := by decide +kernel
