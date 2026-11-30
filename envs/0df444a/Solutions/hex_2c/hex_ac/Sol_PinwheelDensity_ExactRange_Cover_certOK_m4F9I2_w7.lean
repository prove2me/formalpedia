-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:27:41.551142+00:00
-- url     : https://prove2.me/submissions/c133a9ff-5f85-40e7-86d4-d58d6703bb79

import Definitions.hex_bb.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W7 = true := by decide +kernel
