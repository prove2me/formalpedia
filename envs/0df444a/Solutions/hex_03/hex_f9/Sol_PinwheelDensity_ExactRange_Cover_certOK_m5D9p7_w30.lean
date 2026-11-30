-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:52.509147+00:00
-- url     : https://prove2.me/submissions/ee317d99-0cbe-4d81-ae77-784289f1844a

import Definitions.hex_ea.hex_ff.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W30 = true := by decide +kernel
