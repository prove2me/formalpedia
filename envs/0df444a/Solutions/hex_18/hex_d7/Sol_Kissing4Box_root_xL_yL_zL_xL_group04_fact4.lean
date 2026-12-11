-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xL.group04_fact4
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:08.871736+00:00
-- url     : https://prove2.me/submissions/e9e3f4bc-bd0c-41fd-9ef0-fb248ed442e9

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root1s1s1s1 .y).2 = poly_root1s1s1s1s1) := by
  decide +kernel

#print axioms solution
