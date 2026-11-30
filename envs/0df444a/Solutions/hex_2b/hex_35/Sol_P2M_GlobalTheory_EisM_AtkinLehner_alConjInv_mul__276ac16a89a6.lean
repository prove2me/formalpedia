-- Prove2me | solution 1 for P2M_GlobalTheory_EisM_AtkinLehner_alConjInv_mul__276ac16a89a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:03:41.184858+00:00
-- url     : https://prove2.me/submissions/c6329e16-3806-4db1-9231-2dc9a4ac8495

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_bb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionHeckeUEqSumSlash
import Definitions.hex_2d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeTOperatorQExpansionSlashSum
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterSlashSumIndepReps
import Definitions.hex_7f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepTOperator
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChange
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperators
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_mul
import Theorems.hex_b9.hex_f8.Thm_GlobalTheory_EisM_AtkinLehner_alQ_cancel_right
import Theorems.hex_40.hex_7c.Thm_GlobalTheory_EisM_AtkinLehner_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.AtkinLehner
variable {N l : ℕ} {a b c d : ℤ}
namespace GlobalTheory.EisM.AtkinLehner
theorem _root_.solution (h : (N : ℤ) * a * d - l * b * c = 1) (hN : 0 < N) (hl : 0 < l) (A B : M2)
    (hA : ((N * l : ℕ) : ℤ) ∣ A 1 0) (hB : ((N * l : ℕ) : ℤ) ∣ B 1 0) :
    alConjInv N l a b c d (A * B) = alConjInv N l a b c d A * alConjInv N l a b c d B := by
  have hNl : (N : ℤ) * l ≠ 0 := mul_ne_zero (by exact_mod_cast hN.ne') (by exact_mod_cast hl.ne')
  apply alQ_cancel_right h hN
  calc alConjInv N l a b c d (A * B) * alQ N l a b c d = alQ N l a b c d * (A * B) := alConjInv_mul h hNl _ (mul_mem hA hB)
    _ = alConjInv N l a b c d A * alQ N l a b c d * B := by rw [alConjInv_mul h hNl A hA, Matrix.mul_assoc]
    _ = alConjInv N l a b c d A * (alConjInv N l a b c d B * alQ N l a b c d) := by
        rw [alConjInv_mul h hNl B hB, Matrix.mul_assoc]
    _ = _ := (Matrix.mul_assoc _ _ _).symm
end GlobalTheory.EisM.AtkinLehner
