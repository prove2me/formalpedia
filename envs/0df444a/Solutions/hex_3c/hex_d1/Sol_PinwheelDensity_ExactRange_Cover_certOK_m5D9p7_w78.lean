-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w78
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:53.44113+00:00
-- url     : https://prove2.me/submissions/23330d72-d4da-4534-ab7f-9cd12d4b5a63

import Definitions.hex_43.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w78

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W78 = true := by decide +kernel
