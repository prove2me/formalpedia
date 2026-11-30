-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:41:41.864002+00:00
-- url     : https://prove2.me/submissions/c6d45f6f-1405-481d-9642-bd06eccf3588

import Definitions.hex_f3.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m4D9_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W27 = true := by decide +kernel
