-- Prove2me | Definitions.hex_d3.hex_02.Def_PinwheelDensity_ExactRange_Cert_m5PB0_all
-- name    : PinwheelDensity_ExactRange_Cert_m5PB0_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:49.329674+00:00
-- url     : https://prove2.me/theorems/d302d581-43f7-5d0c-be64-4d57f307b842
-- title:
--   Certificate words m5PB0 (all groups)
-- statement:
--   The full certificate data for the covering m5PB0 (balanced ten-task potential domain for $(m,B)=(5,13/15)$): the balanced binary tree (`BT`) whose leaves are the 1 word groups `Cert_m5PB0_w*`, 1 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_18.hex_2b.Def_PinwheelDensity_ExactRange_Cert_m5PB0_w0

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM5PB0All : BT :=
  certM5PB0W0

end PinwheelDensity.ExactRange.Cover


