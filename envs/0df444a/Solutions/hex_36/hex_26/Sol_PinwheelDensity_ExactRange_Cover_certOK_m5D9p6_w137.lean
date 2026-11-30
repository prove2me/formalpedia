-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w137
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:20.661644+00:00
-- url     : https://prove2.me/submissions/b38db7d5-d8c6-429e-a30a-de541e63f79e

import Definitions.hex_55.hex_c9.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w137

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W137 = true := by decide +kernel
