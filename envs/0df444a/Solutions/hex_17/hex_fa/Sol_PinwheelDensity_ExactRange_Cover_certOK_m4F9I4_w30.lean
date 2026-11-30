-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.492935+00:00
-- url     : https://prove2.me/submissions/eba05047-4102-48d6-8699-68ec976d4598

import Definitions.hex_d8.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W30 = true := by decide +kernel
