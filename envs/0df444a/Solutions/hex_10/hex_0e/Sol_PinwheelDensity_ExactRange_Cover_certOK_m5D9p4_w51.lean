-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:47:33.772135+00:00
-- url     : https://prove2.me/submissions/36c1162c-4f25-4cc7-968b-fc8377617963

import Definitions.hex_a2.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W51 = true := by decide +kernel
