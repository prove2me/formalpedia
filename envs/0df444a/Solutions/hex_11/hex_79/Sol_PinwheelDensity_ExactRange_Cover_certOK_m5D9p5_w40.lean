-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:12.613726+00:00
-- url     : https://prove2.me/submissions/891c237e-e5b7-4a26-b2da-f6d10107a50e

import Definitions.hex_f5.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W40 = true := by decide +kernel
