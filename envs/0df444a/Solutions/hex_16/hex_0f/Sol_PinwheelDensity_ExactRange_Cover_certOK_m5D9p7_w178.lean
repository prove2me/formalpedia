-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w178
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:54.180324+00:00
-- url     : https://prove2.me/submissions/2ebda634-5527-4cd5-9b48-9fc01d32b485

import Definitions.hex_aa.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w178

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W178 = true := by decide +kernel
