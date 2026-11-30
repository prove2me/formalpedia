-- Prove2me | Definitions.hex_d3.hex_35.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_all
-- name    : PinwheelDensity_ExactRange_Cert_m4F9I1_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:31.20178+00:00
-- url     : https://prove2.me/theorems/d335ced3-36ea-512c-bad1-bae50ebafc4e
-- title:
--   Certificate words m4F9I1 (all groups)
-- statement:
--   The full certificate data for the covering m4F9I1 (nine-task fold domain for $(m,B)=(4,17/20)$): the balanced binary tree (`BT`) whose leaves are the 5 word groups `Cert_m4F9I1_w*`, 855 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_15.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w0
import Definitions.hex_b1.hex_88.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w1
import Definitions.hex_80.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w2
import Definitions.hex_e0.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w3
import Definitions.hex_10.hex_61.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w4

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM4F9I1All : BT :=
  (nd (nd certM4F9I1W0 certM4F9I1W1) (nd certM4F9I1W2 (nd certM4F9I1W3 certM4F9I1W4)))

end PinwheelDensity.ExactRange.Cover


