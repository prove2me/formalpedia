-- Prove2me | Definitions.hex_0c.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_all
-- name    : PinwheelDensity_ExactRange_Cert_m5D9p9_all
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:14:17.155956+00:00
-- url     : https://prove2.me/theorems/0c4bd63f-cc61-516b-bfd6-873100a24ad9
-- title:
--   Certificate words m5D9p9 (all groups)
-- statement:
--   The full certificate data for the covering m5D9p9 (density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$): the balanced binary tree (`BT`) whose leaves are the 36 word groups `Cert_m5D9p9_w*`, 2834 words in total.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_48.hex_68.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w0
import Definitions.hex_91.hex_c4.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w1
import Definitions.hex_51.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w2
import Definitions.hex_50.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w3
import Definitions.hex_fb.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w4
import Definitions.hex_b9.hex_19.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w5
import Definitions.hex_3d.hex_6b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w6
import Definitions.hex_0a.hex_22.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w7
import Definitions.hex_c2.hex_2f.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w8
import Definitions.hex_70.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w9
import Definitions.hex_6f.hex_2e.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w10
import Definitions.hex_05.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w11
import Definitions.hex_97.hex_86.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w12
import Definitions.hex_c1.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w13
import Definitions.hex_f6.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w14
import Definitions.hex_e3.hex_32.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w15
import Definitions.hex_05.hex_d2.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w16
import Definitions.hex_9e.hex_05.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w17
import Definitions.hex_5b.hex_5b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w18
import Definitions.hex_49.hex_8b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w19
import Definitions.hex_ac.hex_22.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w20
import Definitions.hex_b2.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w21
import Definitions.hex_d5.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w22
import Definitions.hex_09.hex_67.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w23
import Definitions.hex_b6.hex_28.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w24
import Definitions.hex_5d.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w25
import Definitions.hex_9e.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w26
import Definitions.hex_20.hex_74.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w27
import Definitions.hex_c1.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w28
import Definitions.hex_dd.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w29
import Definitions.hex_87.hex_43.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w30
import Definitions.hex_27.hex_53.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w31
import Definitions.hex_0d.hex_de.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w32
import Definitions.hex_35.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w33
import Definitions.hex_c5.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w34
import Definitions.hex_9d.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w35

namespace PinwheelDensity.ExactRange.Cover

noncomputable def certM5D9p9All : BT :=
  (nd (nd (nd (nd (nd certM5D9p9W0 certM5D9p9W1) (nd certM5D9p9W2 certM5D9p9W3)) (nd (nd certM5D9p9W4 certM5D9p9W5) (nd certM5D9p9W6 (nd certM5D9p9W7 certM5D9p9W8)))) (nd (nd (nd certM5D9p9W9 certM5D9p9W10) (nd certM5D9p9W11 certM5D9p9W12)) (nd (nd certM5D9p9W13 certM5D9p9W14) (nd certM5D9p9W15 (nd certM5D9p9W16 certM5D9p9W17))))) (nd (nd (nd (nd certM5D9p9W18 certM5D9p9W19) (nd certM5D9p9W20 certM5D9p9W21)) (nd (nd certM5D9p9W22 certM5D9p9W23) (nd certM5D9p9W24 (nd certM5D9p9W25 certM5D9p9W26)))) (nd (nd (nd certM5D9p9W27 certM5D9p9W28) (nd certM5D9p9W29 certM5D9p9W30)) (nd (nd certM5D9p9W31 certM5D9p9W32) (nd certM5D9p9W33 (nd certM5D9p9W34 certM5D9p9W35))))))

end PinwheelDensity.ExactRange.Cover


