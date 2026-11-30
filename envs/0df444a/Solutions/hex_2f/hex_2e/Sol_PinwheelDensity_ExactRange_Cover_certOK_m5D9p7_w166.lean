-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w166
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:41.604178+00:00
-- url     : https://prove2.me/submissions/fba5ede4-fd23-491d-b1c5-2a07119a16d8

import Definitions.hex_10.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w166

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W166 = true := by decide +kernel
