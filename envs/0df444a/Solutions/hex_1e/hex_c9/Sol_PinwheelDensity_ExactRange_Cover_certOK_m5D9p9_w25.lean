-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:51:18.881969+00:00
-- url     : https://prove2.me/submissions/2ef2e556-3ed5-4fd4-a85c-a7bb500cd76f

import Definitions.hex_5d.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W25 = true := by decide +kernel
