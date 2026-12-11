-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group09
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:40:40.631519+00:00
-- url     : https://prove2.me/submissions/1462e3a3-888f-4fee-9278-9e6031459482

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL
import Theorems.hex_45.hex_1e.Thm_Kissing4Box_root_xL_yR_zR_xL_group09_fact1
import Theorems.hex_3c.hex_a2.Thm_Kissing4Box_root_xL_yR_zR_xL_group09_fact2
import Theorems.hex_b8.hex_f7.Thm_Kissing4Box_root_xL_yR_zR_xL_group09_fact3
import Theorems.hex_e8.hex_91.Thm_Kissing4Box_root_xL_yR_zR_xL_group09_fact4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  ((bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1 .x).2 = gram_root1s1s1s1s1s1s1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1s1s1s1 .y).1 (bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1s1 .y).1 t_root1s1s1s1s1s1s1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1s1s1s1s1s1s1s1 .y).2 = poly_root1s1s1s1s1s1s1s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1s1 .y).2 = gram_root1s1s1s1s1s1s1s1s1s1) := by
  exact ⟨Kissing4Box_root_xL_yR_zR_xL.group09_fact1, Kissing4Box_root_xL_yR_zR_xL.group09_fact2, Kissing4Box_root_xL_yR_zR_xL.group09_fact3, Kissing4Box_root_xL_yR_zR_xL.group09_fact4⟩

#print axioms solution
