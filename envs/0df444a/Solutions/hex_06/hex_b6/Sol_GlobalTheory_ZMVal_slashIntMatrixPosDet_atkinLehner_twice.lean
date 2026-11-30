-- Prove2me | solution 1 for GlobalTheory.ZMVal.slashIntMatrixPosDet_atkinLehner_twice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:33:57.959912+00:00
-- url     : https://prove2.me/submissions/9627449c-69cb-4a95-b737-810f69cf3043

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_9d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinProductSeriesEqDepletedEisensteinProduStatement
import Definitions.hex_94.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerEisStatement
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsEqMulDepEis
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPeriodicWeightsIsModularFormStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_9a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedHeckeUHeckeV
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentities
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqMulAndQExpansion
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_2e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructure
import Definitions.hex_bb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqEqOfPosCoeffEq
import Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionFunctionInjectiveOfPolynomialGrowth
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformProperties
import Definitions.hex_10.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MuModelProductValueNeZeroOfDepleted
import Theorems.hex_c0.hex_42.Thm_P2M_GlobalTheory_ZMVal_slz_smul__d6bbed48065a
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_18.hex_f3.Thm_GlobalTheory_EisM_slz_props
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
open GlobalTheory GlobalTheory.ZMVal
namespace GlobalTheory.ZMVal
theorem _root_.solution (j N l : ℕ) (a₀ b₀ c₀ d₀ : ℤ) (hdet : N * a₀ * d₀ - l * b₀ * c₀ = 1) (hj : 1 ≤ j) (hN : 0 < N)
    (ε : ℤ → ℂ) (f : ℍ → ℂ) (hf : Inv j (N * l) ε f) :
    ∃ d : ℤ, IsCoprime d ((N * l : ℕ) : ℤ) ∧
      slz j !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (slz j !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] f) =
        ((N : ℂ) ^ j / (N : ℂ) ^ 2 * ε d) • f := by
  set W : M2 := !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] with hW
  set γm : M2 := !![(N : ℤ) * a₀ ^ 2 + l * b₀ * c₀, (a₀ + d₀) * b₀; N * l * c₀ * (a₀ + d₀), l * b₀ * c₀ + N * d₀ ^ 2]
    with hγm
  have hγdet : γm.det = 1 := by
    rw [hγm, Matrix.det_fin_two_of]; linear_combination ((N : ℤ) * a₀ * d₀ - l * b₀ * c₀ + 1) * hdet
  let γ : SL(2, ℤ) := ⟨γm, hγdet⟩
  set D : M2 := !![(N : ℤ), 0; 0, (N : ℤ)] with hD
  have hWW : W * W = D * γm := by
    rw [hW, hD, hγm]
    ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hWdet : 0 < W.det := by
    have : W.det = N := by rw [hW, Matrix.det_fin_two_of]; linear_combination (N : ℤ) * hdet
    rw [this]; exact_mod_cast hN
  have hDdet : 0 < D.det := by rw [hD, Matrix.det_fin_two_of]; simp; positivity
  have hprops := GlobalTheory.EisM.slz_props j f hj
  refine ⟨l * b₀ * c₀ + N * d₀ ^ 2, ⟨(N : ℤ) * a₀ ^ 2 + l * b₀ * c₀, -((a₀ + d₀) * b₀ * c₀ * (a₀ + d₀)), ?_⟩, ?_⟩
  · push_cast; linear_combination ((N : ℤ) * a₀ * d₀ - l * b₀ * c₀ + 1) * hdet
  rw [← hprops.1 W W hWdet hWdet, hWW, hprops.1 D γm hDdet (by rw [hγdet]; norm_num)]
  have hDf : slz j D f = ((N : ℂ) ^ j / (N : ℂ) ^ 2) • f := by
    funext τ; rw [hD, hprops.2.2.2.2 N τ hN]; rfl
  rw [hDf, slz_smul']
  have hγ : slz j (γ : M2) f = fun τ => ε (γ 1 1) * f τ :=
    ((hprops.2.2.1 (N * l) ε).1 hf) γ (by
      show ((N * l : ℕ) : ℤ) ∣ γm 1 0
      rw [hγm]; simp; exact ⟨c₀ * (a₀ + d₀), by ring⟩)
  have hγ' : slz j γm f = fun τ => ε (l * b₀ * c₀ + N * d₀ ^ 2) * f τ := by
    rw [show γm = (γ : M2) from rfl, hγ]; rfl
  rw [hγ']
  funext τ; simp only [Pi.smul_apply, smul_eq_mul]; ring
end GlobalTheory.ZMVal
