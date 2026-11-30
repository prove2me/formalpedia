-- Prove2me | Definitions.hex_cc.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_all
-- name    : PinwheelDensity_ExactRange_Cert_m5F9I1_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:13:41.888335+00:00
-- url     : https://prove2.me/theorems/ccaca0b8-b50d-59ed-b213-dcc8a518e51c
-- title:
--   Certificate words m5F9I1 (all groups)
-- statement:
--   The full certificate data for the covering m5F9I1 (nine-task fold domain for $(m,B)=(5,13/15)$): the balanced binary tree (`BT`) whose leaves are the 4 word groups `Cert_m5F9I1_w*`, 533 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_54.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w0
import Definitions.hex_e9.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w1
import Definitions.hex_78.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w2
import Definitions.hex_b8.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w3

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM5F9I1All : BT :=
  (nd (nd certM5F9I1W0 certM5F9I1W1) (nd certM5F9I1W2 certM5F9I1W3))

end PinwheelDensity.ExactRange.Cover


