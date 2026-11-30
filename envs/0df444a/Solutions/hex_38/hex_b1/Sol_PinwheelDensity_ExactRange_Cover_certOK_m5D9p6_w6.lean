-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:20.664311+00:00
-- url     : https://prove2.me/submissions/05bc91c2-45d9-4471-830d-9b17fddda656

import Definitions.hex_2b.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W6 = true := by decide +kernel
