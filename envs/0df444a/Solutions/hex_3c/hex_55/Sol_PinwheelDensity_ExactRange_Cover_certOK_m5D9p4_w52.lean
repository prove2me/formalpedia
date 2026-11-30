-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:14:04.833882+00:00
-- url     : https://prove2.me/submissions/801c610b-6360-4e89-b819-3514a98850f0

import Definitions.hex_ee.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W52 = true := by decide +kernel
