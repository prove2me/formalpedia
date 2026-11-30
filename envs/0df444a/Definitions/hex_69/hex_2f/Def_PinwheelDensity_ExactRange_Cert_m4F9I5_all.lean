-- Prove2me | Definitions.hex_69.hex_2f.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_all
-- name    : PinwheelDensity_ExactRange_Cert_m4F9I5_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:57.037822+00:00
-- url     : https://prove2.me/theorems/692fcb19-7aba-5ee4-bd42-f11bfc6fc01d
-- title:
--   Certificate words m4F9I5 (all groups)
-- statement:
--   The full certificate data for the covering m4F9I5 (nine-task fold domain for $(m,B)=(4,17/20)$): the balanced binary tree (`BT`) whose leaves are the 36 word groups `Cert_m4F9I5_w*`, 5334 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_28.hex_90.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w0
import Definitions.hex_4f.hex_23.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w1
import Definitions.hex_5c.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w2
import Definitions.hex_45.hex_62.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w3
import Definitions.hex_6a.hex_0b.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w4
import Definitions.hex_ac.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w5
import Definitions.hex_55.hex_66.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w6
import Definitions.hex_a4.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w7
import Definitions.hex_a4.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w8
import Definitions.hex_b0.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w9
import Definitions.hex_98.hex_62.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w10
import Definitions.hex_ae.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w11
import Definitions.hex_35.hex_33.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w12
import Definitions.hex_16.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w13
import Definitions.hex_7c.hex_63.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w14
import Definitions.hex_59.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w15
import Definitions.hex_39.hex_e2.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w16
import Definitions.hex_83.hex_58.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w17
import Definitions.hex_a8.hex_12.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w18
import Definitions.hex_63.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w19
import Definitions.hex_27.hex_07.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w20
import Definitions.hex_3a.hex_38.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w21
import Definitions.hex_55.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w22
import Definitions.hex_30.hex_bd.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w23
import Definitions.hex_03.hex_39.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w24
import Definitions.hex_91.hex_36.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w25
import Definitions.hex_a6.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w26
import Definitions.hex_c3.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w27
import Definitions.hex_89.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w28
import Definitions.hex_a0.hex_23.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w29
import Definitions.hex_05.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w30
import Definitions.hex_86.hex_c8.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w31
import Definitions.hex_52.hex_33.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w32
import Definitions.hex_60.hex_34.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w33
import Definitions.hex_f0.hex_46.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w34
import Definitions.hex_45.hex_5f.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w35

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM4F9I5All : BT :=
  (nd (nd (nd (nd (nd certM4F9I5W0 certM4F9I5W1) (nd certM4F9I5W2 certM4F9I5W3)) (nd (nd certM4F9I5W4 certM4F9I5W5) (nd certM4F9I5W6 (nd certM4F9I5W7 certM4F9I5W8)))) (nd (nd (nd certM4F9I5W9 certM4F9I5W10) (nd certM4F9I5W11 certM4F9I5W12)) (nd (nd certM4F9I5W13 certM4F9I5W14) (nd certM4F9I5W15 (nd certM4F9I5W16 certM4F9I5W17))))) (nd (nd (nd (nd certM4F9I5W18 certM4F9I5W19) (nd certM4F9I5W20 certM4F9I5W21)) (nd (nd certM4F9I5W22 certM4F9I5W23) (nd certM4F9I5W24 (nd certM4F9I5W25 certM4F9I5W26)))) (nd (nd (nd certM4F9I5W27 certM4F9I5W28) (nd certM4F9I5W29 certM4F9I5W30)) (nd (nd certM4F9I5W31 certM4F9I5W32) (nd certM4F9I5W33 (nd certM4F9I5W34 certM4F9I5W35))))))

end PinwheelDensity.ExactRange.Cover


