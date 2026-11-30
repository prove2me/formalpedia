-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:49:02.471506+00:00
-- url     : https://prove2.me/submissions/6743b885-4046-4650-829f-43c071efe68d

import Definitions.hex_6b.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W41 = true := by decide +kernel
