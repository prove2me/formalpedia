-- Prove2me | Definitions.hex_43.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_all
-- name    : PinwheelDensity_ExactRange_Cert_m4F9I6_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:33:07.808073+00:00
-- url     : https://prove2.me/theorems/43fa6a15-58da-58a5-855d-c2e78afe16be
-- title:
--   Certificate words m4F9I6 (all groups)
-- statement:
--   The full certificate data for the covering m4F9I6 (nine-task fold domain for $(m,B)=(4,17/20)$): the balanced binary tree (`BT`) whose leaves are the 40 word groups `Cert_m4F9I6_w*`, 5684 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_94.hex_bd.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w0
import Definitions.hex_4b.hex_81.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w1
import Definitions.hex_e8.hex_bb.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w2
import Definitions.hex_56.hex_76.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w3
import Definitions.hex_44.hex_95.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w4
import Definitions.hex_fc.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w5
import Definitions.hex_ab.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w6
import Definitions.hex_b9.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w7
import Definitions.hex_c7.hex_97.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w8
import Definitions.hex_ea.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w9
import Definitions.hex_9e.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w10
import Definitions.hex_15.hex_80.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w11
import Definitions.hex_c3.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w12
import Definitions.hex_9f.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w13
import Definitions.hex_b7.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w14
import Definitions.hex_9a.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w15
import Definitions.hex_68.hex_56.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w16
import Definitions.hex_f4.hex_92.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w17
import Definitions.hex_26.hex_86.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w18
import Definitions.hex_dd.hex_6f.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w19
import Definitions.hex_b3.hex_29.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w20
import Definitions.hex_e1.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w21
import Definitions.hex_72.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w22
import Definitions.hex_b5.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w23
import Definitions.hex_77.hex_76.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w24
import Definitions.hex_3c.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w25
import Definitions.hex_92.hex_94.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w26
import Definitions.hex_8e.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w27
import Definitions.hex_f9.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w28
import Definitions.hex_dd.hex_12.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w29
import Definitions.hex_bc.hex_68.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w30
import Definitions.hex_7f.hex_28.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w31
import Definitions.hex_be.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w32
import Definitions.hex_c4.hex_0c.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w33
import Definitions.hex_14.hex_89.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w34
import Definitions.hex_65.hex_89.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w35
import Definitions.hex_cf.hex_41.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w36
import Definitions.hex_6e.hex_13.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w37
import Definitions.hex_5a.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w38
import Definitions.hex_2b.hex_07.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w39

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM4F9I6All : BT :=
  (nd (nd (nd (nd (nd certM4F9I6W0 certM4F9I6W1) (nd certM4F9I6W2 (nd certM4F9I6W3 certM4F9I6W4))) (nd (nd certM4F9I6W5 certM4F9I6W6) (nd certM4F9I6W7 (nd certM4F9I6W8 certM4F9I6W9)))) (nd (nd (nd certM4F9I6W10 certM4F9I6W11) (nd certM4F9I6W12 (nd certM4F9I6W13 certM4F9I6W14))) (nd (nd certM4F9I6W15 certM4F9I6W16) (nd certM4F9I6W17 (nd certM4F9I6W18 certM4F9I6W19))))) (nd (nd (nd (nd certM4F9I6W20 certM4F9I6W21) (nd certM4F9I6W22 (nd certM4F9I6W23 certM4F9I6W24))) (nd (nd certM4F9I6W25 certM4F9I6W26) (nd certM4F9I6W27 (nd certM4F9I6W28 certM4F9I6W29)))) (nd (nd (nd certM4F9I6W30 certM4F9I6W31) (nd certM4F9I6W32 (nd certM4F9I6W33 certM4F9I6W34))) (nd (nd certM4F9I6W35 certM4F9I6W36) (nd certM4F9I6W37 (nd certM4F9I6W38 certM4F9I6W39))))))

end PinwheelDensity.ExactRange.Cover


