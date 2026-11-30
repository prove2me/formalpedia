-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:51:18.842128+00:00
-- url     : https://prove2.me/submissions/81b58e6a-2d09-4838-b2fd-fd6ddd544b63

import Definitions.hex_c1.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W13 = true := by decide +kernel
