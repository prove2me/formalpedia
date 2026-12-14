-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xL.group03
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:29.701826+00:00
-- url     : https://prove2.me/submissions/c39004eb-904a-4be7-b3c7-240ea966e5f7

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 = gram_root1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1 .z).1 (bisectPair rootGramDegree gram_root1 .z).1 t_root1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1 .z).2 = poly_root1s1) ∧
  ((bisectPair rootGramDegree gram_root1 .z).2 = gram_root1s1) := by
  first | rfl | decide
