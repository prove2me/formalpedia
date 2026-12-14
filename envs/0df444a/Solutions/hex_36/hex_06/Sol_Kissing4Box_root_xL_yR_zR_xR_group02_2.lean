-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xR.group02
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:30.574671+00:00
-- url     : https://prove2.me/submissions/63b265c8-d24c-4d7e-9c73-75535d1fde60

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).2 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root0 .y).1 .z).2 t_root0s0s1 = true) ∧
  ((bisectPair rootPolyDegree poly_root0 .y).2 = poly_root0s1) ∧
  ((bisectPair rootGramDegree gram_root0 .y).2 = gram_root0s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1 .z).1 (bisectPair rootGramDegree gram_root0s1 .z).1 t_root0s1s0 = true) := by
  first | rfl | decide
