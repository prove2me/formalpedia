-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xL.group01
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:22.263275+00:00
-- url     : https://prove2.me/submissions/7dc9175d-58dc-4ab6-a35a-19461afb21cf

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).1 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 t_root0 = true) ∧
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).2 = poly_root1) ∧
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 = gram_root1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1 .z).1 (bisectPair rootGramDegree gram_root1 .z).1 t_root1s0 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
