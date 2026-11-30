-- Prove2me | solution 1 for UnaryQuadraticKKT.Hardness.quadratic_kkt_cls_hard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:48:05.043949+00:00
-- url     : https://prove2.me/submissions/40b936a4-cd0d-4478-ac12-1acfe16a1902

import Theorems.hex_d1.hex_73.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_linear2d_cls_hard
import Theorems.hex_42.hex_88.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_linear2d_to_quadratic
import Theorems.hex_62.hex_d4.Thm_NetworkEquilibriumCLS_LinearNash_clsHard_trans
import Definitions.hex_1a.hex_f6.Def_UnaryQuadraticKKT_Hardness_Output

open NetworkEquilibriumCLS.LinearNash

theorem solution : CLSHard quadraticSearch :=
  clsHard_trans FGHS25.linear2d_cls_hard FGHS25.linear2d_to_quadratic
