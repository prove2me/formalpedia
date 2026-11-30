-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.rep_none_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:43.948229+00:00
-- url     : https://prove2.me/submissions/dd7ae022-5e39-4a3d-b44f-64fff46e9765

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution (q : ℕ) (w : SL(2, ℤ)) :
    rep q w none 0 0 = q * w 0 0 ∧ rep q w none 0 1 = w 0 1 ∧
      rep q w none 1 0 = q * w 1 0 ∧ rep q w none 1 1 = w 1 1 := by
  simp [rep, tri, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
end GlobalTheory.Hk.CommTD
