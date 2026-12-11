-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group06
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:40:40.6356+00:00
-- url     : https://prove2.me/submissions/a82096b0-3cf1-46a0-9625-edd80ad04aee

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL
import Theorems.hex_05.hex_15.Thm_Kissing4Box_root_xL_yR_zR_xL_group06_fact1
import Theorems.hex_c1.hex_d5.Thm_Kissing4Box_root_xL_yR_zR_xL_group06_fact2
import Theorems.hex_83.hex_52.Thm_Kissing4Box_root_xL_yR_zR_xL_group06_fact3
import Theorems.hex_ff.hex_8a.Thm_Kissing4Box_root_xL_yR_zR_xL_group06_fact4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  ((bisectPair rootGramDegree gram_root1s1s1s1 .x).2 = gram_root1s1s1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1 .y).1 (bisectPair rootGramDegree gram_root1s1s1s1s1 .y).1 t_root1s1s1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1s1s1s1 .y).2 = poly_root1s1s1s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root1s1s1s1s1 .y).2 = gram_root1s1s1s1s1s1) := by
  exact ⟨Kissing4Box_root_xL_yR_zR_xL.group06_fact1, Kissing4Box_root_xL_yR_zR_xL.group06_fact2, Kissing4Box_root_xL_yR_zR_xL.group06_fact3, Kissing4Box_root_xL_yR_zR_xL.group06_fact4⟩

#print axioms solution
