-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:41.40153+00:00
-- url     : https://prove2.me/submissions/9ebaba9f-02ce-40f2-9c19-b4328f0a097b

import Definitions.hex_a8.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W23 = true := by decide +kernel
