-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xR.group06
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:21.800137+00:00
-- url     : https://prove2.me/submissions/cac98b04-d815-4141-8881-94fceed0f8c9

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1 .y).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).2 .x).2 .x).2 .y).1 t_root1s1s1s1s0 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1 .y).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).2 .x).2 .x).2 .y).2 t_root1s1s1s1s1 = true) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

#print axioms solution
