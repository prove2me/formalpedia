-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xL.group04_fact2
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:06.373707+00:00
-- url     : https://prove2.me/submissions/51752e43-8835-4db6-82fb-b04322522492

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s0 .x).1 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root1s1s1s1 .y).1 .x).1 t_root1s1s1s1s0s0 = true) := by
  decide +kernel

#print axioms solution
