-- Prove2me | solution 1 for GlobalTheory.EisM.AtkinLehner.lrep_alConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:16:36.008129+00:00
-- url     : https://prove2.me/submissions/7a357063-a6f1-4db1-9cdc-1b5cdf312171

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
import Theorems.hex_d4.hex_57.Thm_GlobalTheory_EisM_AtkinLehner_alConj_mem
import Theorems.hex_42.hex_d4.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_mem
import Theorems.hex_33.hex_df.Thm_GlobalTheory_EisM_AtkinLehner_alConj_det
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_det
import Theorems.hex_21.hex_c5.Thm_GlobalTheory_EisM_AtkinLehner_alConj_alConjInv
import Theorems.hex_5a.hex_53.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_alConj
import Theorems.hex_de.hex_40.Thm_GlobalTheory_EisM_AtkinLehner_alConj_mul
import Theorems.hex_2b.hex_35.Thm_P2M_GlobalTheory_EisM_AtkinLehner_alConjInv_mul__276ac16a89a6
import Theorems.hex_97.hex_5a.Thm_GlobalTheory_EisM_AtkinLehner_coe_to_gamma0
import Theorems.hex_22.hex_b0.Thm_GlobalTheory_EisM_AtkinLehner_gamma0_lowerLeft_dvd_level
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.AtkinLehner
variable {N l : ℕ} {a b c d : ℤ}
namespace GlobalTheory.EisM.AtkinLehner
theorem _root_.solution (h : (N : ℤ) * a * d - l * b * c = 1) (hN : 0 < N) (hl : 0 < l) (Δ : Set M2)
    (hΔ : ∀ δ ∈ Δ, ((N * l : ℕ) : ℤ) ∣ δ 1 0) (hφ : ∀ δ ∈ Δ, alConj N l a b c d δ ∈ Δ)
    (hψ : ∀ δ ∈ Δ, alConjInv N l a b c d δ ∈ Δ) {ι : Type} (β : ι → M2) (hβ : LRep (N * l) Δ β) :
    LRep (N * l) Δ (fun i => alConj N l a b c d (β i)) := by
  have hG : ∀ γ : Gamma0 (N * l), ((N * l : ℕ) : ℤ) ∣ ((γ : SL(2, ℤ)) : M2) 1 0 := fun γ => gamma0_lowerLeft_dvd_level γ
  have hGdet : ∀ γ : Gamma0 (N * l), ((γ : SL(2, ℤ)) : M2).det = 1 := fun γ => (γ : SL(2, ℤ)).2
  let ψG : Gamma0 (N * l) → Gamma0 (N * l) := fun γ => toG0 (N * l) (alConjInv N l a b c d ((γ : SL(2, ℤ)) : M2))
    (by rw [alConjInv_det h hN hl _ (hG γ), hGdet]) (alConjInv_mem _)
  let φG : Gamma0 (N * l) → Gamma0 (N * l) := fun γ => toG0 (N * l) (alConj N l a b c d ((γ : SL(2, ℤ)) : M2))
    (by rw [alConj_det h hN hl _ (hG γ), hGdet]) (alConj_mem _)
  have hβΔ : ∀ i, β i ∈ Δ := fun i => by
    have := hβ.mapsTo (Set.mem_univ ((1 : Gamma0 (N * l)), i))
    simpa using this
  have e1 : ∀ (γ : Gamma0 (N * l)) i, alConjInv N l a b c d (((γ : SL(2, ℤ)) : M2) * alConj N l a b c d (β i))
      = (((ψG γ : Gamma0 (N * l)) : SL(2, ℤ)) : M2) * β i := by
    intro γ i
    rw [alConjInv_mul' h hN hl _ _ (hG γ) (alConj_mem _), alConjInv_alConj h hN hl _ (hΔ _ (hβΔ i))]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨γ, i⟩ -
    show ((γ : SL(2, ℤ)) : M2) * alConj N l a b c d (β i) ∈ Δ
    have e : ((γ : SL(2, ℤ)) : M2) * alConj N l a b c d (β i)
        = alConj N l a b c d ((((ψG γ : Gamma0 (N * l)) : SL(2, ℤ)) : M2) * β i) := by
      rw [show (((ψG γ : Gamma0 (N * l)) : SL(2, ℤ)) : M2) = alConjInv N l a b c d ((γ : SL(2, ℤ)) : M2) from rfl,
        alConj_mul h hN hl _ _ (alConjInv_mem _) (hΔ _ (hβΔ i)), alConj_alConjInv h hN hl _ (hG γ)]
    rw [e]
    exact hφ _ (hβ.mapsTo (Set.mem_univ (ψG γ, i)))
  · rintro ⟨γ, i⟩ - ⟨γ', j⟩ - hE
    simp only at hE
    have := hβ.injOn (Set.mem_univ (ψG γ, i)) (Set.mem_univ (ψG γ', j)) (by
      show (((ψG γ : Gamma0 (N * l)) : SL(2, ℤ)) : M2) * β i = (((ψG γ' : Gamma0 (N * l)) : SL(2, ℤ)) : M2) * β j
      rw [← e1, ← e1, hE])
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, rfl⟩ := this
    have h2 : ((γ : SL(2, ℤ)) : M2) = ((γ' : SL(2, ℤ)) : M2) := by
      have h3 := congrArg (fun g : Gamma0 (N * l) => alConj N l a b c d ((g : SL(2, ℤ)) : M2)) h1
      simp only [ψG, coe_to_gamma0] at h3
      rwa [alConj_alConjInv h hN hl _ (hG γ), alConj_alConjInv h hN hl _ (hG γ')] at h3
    have : γ = γ' := Subtype.ext (Subtype.ext h2)
    rw [this]
  · intro δ hδ
    obtain ⟨⟨γ, i⟩, -, hγ⟩ := hβ.surjOn (hψ δ hδ)
    simp only at hγ
    refine ⟨(φG γ, i), Set.mem_univ _, ?_⟩
    show (((φG γ : Gamma0 (N * l)) : SL(2, ℤ)) : M2) * alConj N l a b c d (β i) = δ
    rw [show (((φG γ : Gamma0 (N * l)) : SL(2, ℤ)) : M2) = alConj N l a b c d ((γ : SL(2, ℤ)) : M2) from rfl,
      ← alConj_mul h hN hl _ _ (hG γ) (hΔ _ (hβΔ i)), hγ, alConj_alConjInv h hN hl _ (hΔ _ hδ)]
end GlobalTheory.EisM.AtkinLehner
