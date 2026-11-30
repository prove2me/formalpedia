-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.572513+00:00
-- url     : https://prove2.me/submissions/d9efa1e2-5bec-4706-9ffa-c7d8d30fd948

import Definitions.hex_27.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W21 = true := by decide +kernel
