-- Prove2me | Definitions.hex_6a.hex_b4.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_all
-- name    : PinwheelDensity_ExactRange_Cert_m4F9I12_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T21:02:41.12758+00:00
-- url     : https://prove2.me/theorems/6ab45df3-eb74-54b9-a305-edd2aa831b34
-- title:
--   Certificate words m4F9I12 (all groups)
-- statement:
--   The full certificate data for the covering m4F9I12 (nine-task fold domain for $(m,B)=(4,17/20)$): the balanced binary tree (`BT`) whose leaves are the 13 word groups `Cert_m4F9I12_w*`, 1741 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_48.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w0
import Definitions.hex_bc.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w1
import Definitions.hex_87.hex_f9.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w2
import Definitions.hex_2a.hex_be.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w3
import Definitions.hex_c4.hex_42.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w4
import Definitions.hex_60.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w5
import Definitions.hex_48.hex_46.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w6
import Definitions.hex_26.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w7
import Definitions.hex_31.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w8
import Definitions.hex_23.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w9
import Definitions.hex_65.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w10
import Definitions.hex_46.hex_16.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w11
import Definitions.hex_3e.hex_8b.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w12

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM4F9I12All : BT :=
  (nd (nd (nd certM4F9I12W0 (nd certM4F9I12W1 certM4F9I12W2)) (nd certM4F9I12W3 (nd certM4F9I12W4 certM4F9I12W5))) (nd (nd certM4F9I12W6 (nd certM4F9I12W7 certM4F9I12W8)) (nd (nd certM4F9I12W9 certM4F9I12W10) (nd certM4F9I12W11 certM4F9I12W12))))

end PinwheelDensity.ExactRange.Cover


