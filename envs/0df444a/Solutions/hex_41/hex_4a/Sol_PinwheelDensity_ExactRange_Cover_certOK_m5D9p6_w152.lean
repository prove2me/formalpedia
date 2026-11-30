-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w152
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:16:36.295138+00:00
-- url     : https://prove2.me/submissions/f00cb74a-7f68-4572-b817-63d3aba23aca

import Definitions.hex_e4.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w152

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W152 = true := by decide +kernel
