-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w119
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.615853+00:00
-- url     : https://prove2.me/submissions/cbc63b31-d771-4c73-8469-fbd1eba042bd

import Definitions.hex_97.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w119

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W119 = true := by decide +kernel
