-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group03
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:26:04.925911+00:00
-- url     : https://prove2.me/submissions/67478b49-7a51-4db0-8d33-7310c7004bc2

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 = gram_root1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1 .z).1 (bisectPair rootGramDegree gram_root1 .z).1 t_root1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1 .z).2 = poly_root1s1) ∧
  ((bisectPair rootGramDegree gram_root1 .z).2 = gram_root1s1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
