-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group08_fact3
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:11.926063+00:00
-- url     : https://prove2.me/submissions/cb8f7021-f59b-4620-929a-8cdd7ab00c01

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1 .y).1 t_root0s1s1s1s1s0s1s1s1s1s0 = true) := by
  decide +kernel

#print axioms solution
