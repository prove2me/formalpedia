-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:12:49.261001+00:00
-- url     : https://prove2.me/submissions/08d40199-8d92-4ba8-8067-e375e1251469

import Definitions.hex_e3.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4D9_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W24 = true := by decide +kernel
