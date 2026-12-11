-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group09_fact2
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:01.267279+00:00
-- url     : https://prove2.me/submissions/2e3561fb-ab72-4464-acf8-b0ba772fd13e

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1s1s1s1 .y).1 (bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1s1 .y).1 t_root1s1s1s1s1s1s1s1s1s0 = true) := by
  decide +kernel

#print axioms solution
