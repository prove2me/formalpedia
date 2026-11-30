-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.942712+00:00
-- url     : https://prove2.me/submissions/6ca07365-2c7c-42e6-a491-b7d4322be5ec

import Definitions.hex_4e.hex_24.Def_PinwheelDensity_ExactRange_Cert_m4D9_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W9 = true := by decide +kernel
