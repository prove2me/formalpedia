-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w120
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.719591+00:00
-- url     : https://prove2.me/submissions/31e55abd-3701-45c6-bf2b-3538ea7a4326

import Definitions.hex_e1.hex_80.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w120

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W120 = true := by decide +kernel
