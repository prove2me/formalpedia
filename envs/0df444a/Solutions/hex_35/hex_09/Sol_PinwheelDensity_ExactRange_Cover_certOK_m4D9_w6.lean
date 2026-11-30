-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:28.43598+00:00
-- url     : https://prove2.me/submissions/6bc695e2-a6b4-4e48-be02-9d0cbcef316b

import Definitions.hex_0c.hex_13.Def_PinwheelDensity_ExactRange_Cert_m4D9_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W6 = true := by decide +kernel
