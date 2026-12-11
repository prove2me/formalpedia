-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group02
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:26:38.656152+00:00
-- url     : https://prove2.me/submissions/7117b058-3b75-491a-bdf7-f376eae0f99b

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).2 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root0 .y).1 .z).2 t_root0s0s1 = true) ∧
  ((bisectPair rootPolyDegree poly_root0 .y).2 = poly_root0s1) ∧
  ((bisectPair rootGramDegree gram_root0 .y).2 = gram_root0s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1 .z).1 (bisectPair rootGramDegree gram_root0s1 .z).1 t_root0s1s0 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
