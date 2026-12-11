-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xL.group04
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:38:14.963855+00:00
-- url     : https://prove2.me/submissions/e5fa2c75-350c-4f99-bd09-8b5758e4e420

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL
import Theorems.hex_65.hex_68.Thm_Kissing4Box_root_xL_yL_zL_xL_group04_fact1
import Theorems.hex_26.hex_4b.Thm_Kissing4Box_root_xL_yL_zL_xL_group04_fact2
import Theorems.hex_6c.hex_5e.Thm_Kissing4Box_root_xL_yL_zL_xL_group04_fact3
import Theorems.hex_18.hex_d7.Thm_Kissing4Box_root_xL_yL_zL_xL_group04_fact4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root1s1s1s1 .y).1 = poly_root1s1s1s1s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s0 .x).1 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root1s1s1s1 .y).1 .x).1 t_root1s1s1s1s0s0 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s0 .x).2 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root1s1s1s1 .y).1 .x).2 t_root1s1s1s1s0s1 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1s1s1 .y).2 = poly_root1s1s1s1s1) := by
  exact ⟨Kissing4Box_root_xL_yL_zL_xL.group04_fact1, Kissing4Box_root_xL_yL_zL_xL.group04_fact2, Kissing4Box_root_xL_yL_zL_xL.group04_fact3, Kissing4Box_root_xL_yL_zL_xL.group04_fact4⟩

#print axioms solution
