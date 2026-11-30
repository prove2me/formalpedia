-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w67
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:07.462903+00:00
-- url     : https://prove2.me/submissions/7e886eaf-a5b8-4d0f-bcb2-c61dd7694a0e

import Definitions.hex_b7.hex_84.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w67

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W67 = true := by decide +kernel
