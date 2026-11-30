-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.382657+00:00
-- url     : https://prove2.me/submissions/01d3af79-6583-4140-8304-2ca03835747e

import Definitions.hex_c6.hex_d9.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W18 = true := by decide +kernel
