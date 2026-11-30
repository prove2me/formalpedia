-- Prove2me | solution 1 for GlobalTheory.EisM.measMu_zm_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:48.656635+00:00
-- url     : https://prove2.me/submissions/9cd41038-c7e7-44eb-8324-60fcae935e91

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_d1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IterULevelValStable
import Definitions.hex_18.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsNormCharLeOne
import Definitions.hex_2e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructure
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformProperties
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinTameWeightSecondEqCharacterSumStatement
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MuModelProductIsModularFormCoeffSeqLocallyAlgebrStatement
import Definitions.hex_ef.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqEisensteinProductParityStatement
import Definitions.hex_11.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMuModelMeasureOfEigenfunctional
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM
namespace GlobalTheory.EisM
theorem _root_.solution {κ : Type*} (k l : ℕ) (u : ℤ → ℂ) (s : Finset κ) (a : κ → ℂ) (w : κ → ℤ → ℂ)
    (F : ℕ → ℕ → ℂ) (n : ℕ) :
    Zm k l u (fun B => ∑ i ∈ s, a i * w i B) F n = ∑ i ∈ s, a i * Zm k l u (w i) F n := by
  unfold Zm
  have key : ∀ (p x y : ℕ × ℕ), (if l ∣ p.1 ∨ l ∣ p.2 then (0 : ℂ) else
      (x.1 : ℂ) ^ (k - 2) * u x.1 * (∑ i ∈ s, a i * w i y.1) * F x.1 y.2) =
      ∑ i ∈ s, a i * (if l ∣ p.1 ∨ l ∣ p.2 then (0 : ℂ) else (x.1 : ℂ) ^ (k - 2) * u x.1 * w i y.1 * F x.1 y.2) := by
    intro p x y
    split_ifs
    · simp
    · rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp only [key]
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := s)]
end GlobalTheory.EisM
