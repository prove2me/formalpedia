-- Prove2me | solution 3 for ColomboGeneralK2.continuous_matrix_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:50:42.244646+00:00
-- url     : https://prove2.me/submissions/1bca5137-aed8-47ed-8056-c4adb98ef4b4

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
theorem solution (n : Nat) :
    Continuous (fun A : Matrix (Fin n) (Fin n) Real ↦ A.det) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
