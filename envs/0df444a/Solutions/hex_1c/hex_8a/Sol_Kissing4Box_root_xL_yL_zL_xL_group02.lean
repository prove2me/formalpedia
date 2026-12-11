-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xL.group02
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:39.827502+00:00
-- url     : https://prove2.me/submissions/64df98ac-69da-4b6c-aae9-f6392162b264

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root1 .z).2 = poly_root1s1) ∧
  ((bisectPair rootGramDegree gram_root1 .z).2 = gram_root1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1 .y).1 (bisectPair rootGramDegree gram_root1s1 .y).1 t_root1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1 .y).2 = poly_root1s1s1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
