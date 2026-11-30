-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.repG_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:21:11.177936+00:00
-- url     : https://prove2.me/submissions/265ef8f7-e806-41a8-a6ab-85ef7d5acc84

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_aa.hex_33.Thm_GlobalTheory_Hk_CommTD_repG_val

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
theorem _root_.solution {q : ℕ} (hq : 0 < q) (w : SL(2, ℤ)) :
    repG hq w none = Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) w) * diagG hq := by
  apply Units.ext
  rw [repG_val, rep, map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri, diagG]
end GlobalTheory.Hk.CommTD
