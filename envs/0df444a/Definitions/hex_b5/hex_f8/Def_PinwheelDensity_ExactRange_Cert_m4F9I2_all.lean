-- Prove2me | Definitions.hex_b5.hex_f8.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_all
-- name    : PinwheelDensity_ExactRange_Cert_m4F9I2_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:02:11.871867+00:00
-- url     : https://prove2.me/theorems/b5f806cc-898b-5e6c-bbef-e04b6e509092
-- title:
--   Certificate words m4F9I2 (all groups)
-- statement:
--   The full certificate data for the covering m4F9I2 (nine-task fold domain for $(m,B)=(4,17/20)$): the balanced binary tree (`BT`) whose leaves are the 12 word groups `Cert_m4F9I2_w*`, 860 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_09.hex_91.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w0
import Definitions.hex_74.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w1
import Definitions.hex_24.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w2
import Definitions.hex_56.hex_55.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w3
import Definitions.hex_cf.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w4
import Definitions.hex_c6.hex_19.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w5
import Definitions.hex_7f.hex_b3.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w6
import Definitions.hex_bb.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w7
import Definitions.hex_95.hex_0a.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w8
import Definitions.hex_c6.hex_87.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w9
import Definitions.hex_d3.hex_08.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w10
import Definitions.hex_ac.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w11

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM4F9I2All : BT :=
  (nd (nd (nd certM4F9I2W0 (nd certM4F9I2W1 certM4F9I2W2)) (nd certM4F9I2W3 (nd certM4F9I2W4 certM4F9I2W5))) (nd (nd certM4F9I2W6 (nd certM4F9I2W7 certM4F9I2W8)) (nd certM4F9I2W9 (nd certM4F9I2W10 certM4F9I2W11))))

end PinwheelDensity.ExactRange.Cover


