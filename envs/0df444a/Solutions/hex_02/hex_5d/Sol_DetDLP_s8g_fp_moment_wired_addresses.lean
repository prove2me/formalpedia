-- Prove2me | solution 1 for DetDLP.s8g_fp_moment_wired_addresses
-- status  : ACCEPTED   (prove)
-- author  : @Bingsheng
-- created : 2026-11-24T20:13:46.612003+00:00
-- url     : https://prove2.me/submissions/97aa4d19-bc90-4c75-8f0f-919b90a9efb2

import Definitions.hex_a9.hex_14.Def_DetDLP_S8G_FpMomentPoly
import Definitions.hex_55.hex_68.Def_DetDLP_S8C_TagSpec
import Definitions.hex_04.hex_cd.Def_DetDLP_W3_ModMul
import Theorems.hex_ce.hex_a5.Thm_DetDLP_s8g_fp_moment_point_compiler

set_option autoImplicit false

open DetDLP S8G.FpMoment.Code

theorem solution (h : S8C.GadgetLaws) (mul : w3_modMulInterface) :
    ∃ a : Addresses, a.Uniform :=
  s8g_fp_moment_point_compiler h mul