-- Prove2me | solution 4 for ColomboGeneralK2.continuous_matrix_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:49.681005+00:00
-- url     : https://prove2.me/submissions/500c817f-a3b3-4fb3-b409-6f5ff2c246ce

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold A.det; first | fun_prop | continuity | measurability | simp_all | aesop)
