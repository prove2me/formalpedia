-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:43.91061+00:00
-- url     : https://prove2.me/submissions/43c1008e-252c-4e6e-97c6-edd60be50a8c

import Definitions.hex_fa.hex_df.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W50 = true := by decide +kernel
