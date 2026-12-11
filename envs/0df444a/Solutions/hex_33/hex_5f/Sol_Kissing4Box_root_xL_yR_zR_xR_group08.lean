-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group08
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:41:10.384187+00:00
-- url     : https://prove2.me/submissions/41aafedf-954c-4414-bf4b-d31e4cf57d68

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
import Theorems.hex_d5.hex_3a.Thm_Kissing4Box_root_xL_yR_zR_xR_group08_fact1
import Theorems.hex_b8.hex_1c.Thm_Kissing4Box_root_xL_yR_zR_xR_group08_fact2
import Theorems.hex_0a.hex_c0.Thm_Kissing4Box_root_xL_yR_zR_xR_group08_fact3
import Theorems.hex_3b.hex_aa.Thm_Kissing4Box_root_xL_yR_zR_xR_group08_fact4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1 .z).2 = poly_root0s1s1s1s1s0s1s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1 .z).2 = gram_root0s1s1s1s1s0s1s1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1 .y).1 t_root0s1s1s1s1s0s1s1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1 .y).2 = poly_root0s1s1s1s1s0s1s1s1s1s1) := by
  exact ⟨Kissing4Box_root_xL_yR_zR_xR.group08_fact1, Kissing4Box_root_xL_yR_zR_xR.group08_fact2, Kissing4Box_root_xL_yR_zR_xR.group08_fact3, Kissing4Box_root_xL_yR_zR_xR.group08_fact4⟩

#print axioms solution
