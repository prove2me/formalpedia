-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xR.group02
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:39.951588+00:00
-- url     : https://prove2.me/submissions/82985fec-a2f9-4215-80b2-4eb8c376666f

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).1 (bisectPair rootGramDegree gram_root0s0 .z).1 t_root0s0s0 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).2 (bisectPair rootGramDegree gram_root0s0 .z).2 t_root0s0s1 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0 .x).2 (bisectPair rootGramDegree gram_root0 .x).2 t_root0s1 = true) ∧
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).2 = poly_root1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
