-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.578188+00:00
-- url     : https://prove2.me/submissions/34a8b653-3c07-4eaf-a657-522f69583a42

import Definitions.hex_a6.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W29 = true := by decide +kernel
