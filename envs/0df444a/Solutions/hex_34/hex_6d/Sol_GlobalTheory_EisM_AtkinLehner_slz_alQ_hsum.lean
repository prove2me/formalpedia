-- Prove2me | solution 1 for GlobalTheory.EisM.AtkinLehner.slz_alQ_hsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:32:20.991141+00:00
-- url     : https://prove2.me/submissions/a0c4b09b-d227-48a1-995d-1d10e92a4f9d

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
import Theorems.hex_15.hex_5b.Thm_GlobalTheory_EisM_AtkinLehner_alQ_det
import Theorems.hex_33.hex_df.Thm_GlobalTheory_EisM_AtkinLehner_alConj_det
import Theorems.hex_32.hex_34.Thm_GlobalTheory_EisM_AtkinLehner_lrep_alConj
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_EisM_AtkinLehner_weight_alConj
import Theorems.hex_d6.hex_28.Thm_GlobalTheory_EisM_AtkinLehner_slz_fsum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_30.hex_45.Thm_GlobalTheory_EisM_RepInd_hsum_indep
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.AtkinLehner
variable {N l : ℕ} {a b c d : ℤ}
namespace GlobalTheory.EisM.AtkinLehner
theorem _root_.solution (k : ℕ) (χ : DirichletCharacter ℂ N) (h : (N : ℤ) * a * d - l * b * c = 1) (hk : 1 ≤ k)
    (hN : 0 < N) (hl : 0 < l) (Δ : Set M2) (m : ℕ) (hm0 : 0 < m) (hm : m.Coprime N)
    (hΔ : ∀ δ ∈ Δ, δ.det = m ∧ ((N * l : ℕ) : ℤ) ∣ δ 1 0) (hφ : ∀ δ ∈ Δ, alConj N l a b c d δ ∈ Δ)
    (hψ : ∀ δ ∈ Δ, alConjInv N l a b c d δ ∈ Δ) {ι : Type} [Fintype ι] (β : ι → M2) (hβ : LRep (N * l) Δ β)
    (f f' : ℍ → ℂ) (hf' : f' = slz k (alQ N l a b c d) f) (hinv : Inv k (N * l) (ch χ⁻¹) f') :
    slz k (alQ N l a b c d) (hsum k (ch χ) β f) = ch χ m • hsum k (ch χ⁻¹) β f' := by
  obtain ⟨hmul, -⟩ := slz_props k f hk
  have hNl : (N : ℤ) * l ≠ 0 := mul_ne_zero (by exact_mod_cast hN.ne') (by exact_mod_cast hl.ne')
  have hQ : 0 < (alQ N l a b c d).det := by rw [alQ_det h]; exact_mod_cast hN
  have hβΔ : ∀ i, β i ∈ Δ := fun i => by
    have := hβ.mapsTo (Set.mem_univ ((1 : Gamma0 (N * l)), i))
    simpa using this
  have hβd : ∀ i, 0 < (β i).det := fun i => by rw [(hΔ _ (hβΔ i)).1]; exact_mod_cast hm0
  have hφβ := lrep_alConj h hN hl Δ (fun δ hδ => (hΔ δ hδ).2) hφ hψ β hβ
  have hind := RepInd.hsum_indep k (N * l) N χ⁻¹ Δ ι ι _ β f' hk (dvd_mul_right N l)
    (fun δ hδ => ⟨by rw [(hΔ δ hδ).1]; exact_mod_cast hm0,
      dvd_trans ⟨l, by push_cast; ring⟩ (hΔ δ hδ).2⟩) hφβ hβ hinv
  rw [← hind]
  funext τ
  have hterm : ∀ i, slz k (alQ N l a b c d) (slz k (β i) f) = slz k (alConj N l a b c d (β i)) f' := by
    intro i
    rw [← hmul _ _ (hβd i) hQ, ← mul_alConj h hNl _ (hΔ _ (hβΔ i)).2,
      hmul _ _ hQ (by rw [alConj_det h hN hl _ (hΔ _ (hβΔ i)).2]; exact hβd i), hf']
  rw [show hsum k (ch χ) β f = fun σ => ∑ i, ch χ (β i 0 0) * slz k (β i) f σ from rfl, slz_fsum]
  simp only [Pi.smul_apply, smul_eq_mul, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm i, weight_alConj χ h hN hl m hm (β i) (hΔ _ (hβΔ i)).1 (hΔ _ (hβΔ i)).2]
  ring
end GlobalTheory.EisM.AtkinLehner
