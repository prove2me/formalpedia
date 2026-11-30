-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:23.821743+00:00
-- url     : https://prove2.me/submissions/2925015e-bb69-4580-bdea-d20c23e72b9f

import Definitions.hex_24.hex_45.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W51 = true := by decide +kernel
