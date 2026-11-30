-- Prove2me | solution 1 for GlobalTheory.EisM.AtkinLehner.alConj_alConjInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:08:13.499267+00:00
-- url     : https://prove2.me/submissions/d21b6a4b-d760-495d-9e88-84b04d22ae1b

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
import Theorems.hex_87.hex_24.Thm_GlobalTheory_EisM_AtkinLehner_mul_alConj
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_mul
import Theorems.hex_96.hex_78.Thm_GlobalTheory_EisM_AtkinLehner_alQ_cancel_left
import Theorems.hex_42.hex_d4.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_mem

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
theorem _root_.solution (h : (N : ℤ) * a * d - l * b * c = 1) (hN : 0 < N) (hl : 0 < l) (M : M2)
    (hM : ((N * l : ℕ) : ℤ) ∣ M 1 0) : alConj N l a b c d (alConjInv N l a b c d M) = M := by
  have hNl : (N : ℤ) * l ≠ 0 := mul_ne_zero (by exact_mod_cast hN.ne') (by exact_mod_cast hl.ne')
  apply alQ_cancel_left h hN
  rw [mul_alConj h hNl _ (alConjInv_mem M), alConjInv_mul h hNl M hM]
end GlobalTheory.EisM.AtkinLehner
