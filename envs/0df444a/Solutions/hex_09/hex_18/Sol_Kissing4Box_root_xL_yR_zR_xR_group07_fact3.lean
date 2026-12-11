-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group07_fact3
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:07.356842+00:00
-- url     : https://prove2.me/submissions/3bbe84c4-34f9-42ec-935b-ae9c75fb0841

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  ((bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1 .y).2 = gram_root0s1s1s1s1s0s1s1s1) := by
  decide +kernel

#print axioms solution
