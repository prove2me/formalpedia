-- Prove2me | Definitions.hex_c1.hex_3a.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_all
-- name    : PinwheelDensity_ExactRange_Cert_m4F9I11_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:54.899139+00:00
-- url     : https://prove2.me/theorems/c13ac0a0-4969-5872-9123-a9b8e8f1fa9f
-- title:
--   Certificate words m4F9I11 (all groups)
-- statement:
--   The full certificate data for the covering m4F9I11 (nine-task fold domain for $(m,B)=(4,17/20)$): the balanced binary tree (`BT`) whose leaves are the 20 word groups `Cert_m4F9I11_w*`, 2741 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_df.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w0
import Definitions.hex_c6.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w1
import Definitions.hex_e5.hex_6a.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w2
import Definitions.hex_37.hex_64.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w3
import Definitions.hex_5f.hex_13.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w4
import Definitions.hex_09.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w5
import Definitions.hex_a5.hex_16.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w6
import Definitions.hex_5b.hex_03.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w7
import Definitions.hex_79.hex_95.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w8
import Definitions.hex_5c.hex_c8.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w9
import Definitions.hex_13.hex_f6.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w10
import Definitions.hex_81.hex_c4.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w11
import Definitions.hex_ba.hex_55.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w12
import Definitions.hex_42.hex_06.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w13
import Definitions.hex_d2.hex_20.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w14
import Definitions.hex_49.hex_ae.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w15
import Definitions.hex_b8.hex_a5.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w16
import Definitions.hex_24.hex_14.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w17
import Definitions.hex_fa.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w18
import Definitions.hex_08.hex_0c.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w19

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM4F9I11All : BT :=
  (nd (nd (nd (nd certM4F9I11W0 certM4F9I11W1) (nd certM4F9I11W2 (nd certM4F9I11W3 certM4F9I11W4))) (nd (nd certM4F9I11W5 certM4F9I11W6) (nd certM4F9I11W7 (nd certM4F9I11W8 certM4F9I11W9)))) (nd (nd (nd certM4F9I11W10 certM4F9I11W11) (nd certM4F9I11W12 (nd certM4F9I11W13 certM4F9I11W14))) (nd (nd certM4F9I11W15 certM4F9I11W16) (nd certM4F9I11W17 (nd certM4F9I11W18 certM4F9I11W19)))))

end PinwheelDensity.ExactRange.Cover


