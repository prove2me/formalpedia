-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w91
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:10.450015+00:00
-- url     : https://prove2.me/submissions/62317a96-9b5e-4a38-a3bc-6dab07647ba3

import Definitions.hex_85.hex_90.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w91

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W91 = true := by decide +kernel
