-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:32.035645+00:00
-- url     : https://prove2.me/submissions/0c062ad9-d954-4112-a4e7-6ac659475d2c

import Definitions.hex_cd.hex_ce.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W35 = true := by decide +kernel
