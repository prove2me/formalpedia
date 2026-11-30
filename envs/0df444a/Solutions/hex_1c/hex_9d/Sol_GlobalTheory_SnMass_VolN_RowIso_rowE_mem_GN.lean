-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.RowIso.rowE_mem_GN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:02:47.051131+00:00
-- url     : https://prove2.me/submissions/36538eeb-0924-45d8-a606-abc93cd21ae9

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroup
import Theorems.hex_2f.hex_2e.Thm_GlobalTheory_SnMass_VolN_RowIso_form_herm
import Theorems.hex_7c.hex_a7.Thm_GlobalTheory_SnMass_VolN_RowIso_rowE_mulVec
import Theorems.hex_ae.hex_ef.Thm_GlobalTheory_SnMass_VolN_RowIso_isUn_of_form
import Theorems.hex_07.hex_37.Thm_GlobalTheory_SnMass_VolN_RowIso_form_rowE
import Theorems.hex_ea.hex_cb.Thm_GlobalTheory_SnMass_VolN_RowIso_rowE_inv
import Theorems.hex_d5.hex_95.Thm_GlobalTheory_SnMass_VolN_RowIso_rowE_mem
import Theorems.hex_e8.hex_23.Thm_GlobalTheory_SnMass_VolN_RowIso_form_col_col
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_SnMass_FrameDual_Stab_mul
import Theorems.hex_30.hex_8e.Thm_GlobalTheory_SnMass_FrameDual_dInv_ne_zero
import Theorems.hex_ab.hex_6f.Thm_GlobalTheory_SnMass_FrameDual_frameDualTupleIdeals_castAdd
import Theorems.hex_40.hex_f5.Thm_GlobalTheory_SnMass_FrameDual_stab_dInv
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.RowIso
open GlobalTheory.SnMass.FrameDual
namespace GlobalTheory.SnMass.VolN.RowIso
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E) (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ), IsVolData σ J Λ P f T A s → ∀ (a : Fin r) (y : Fin (2 * r + k + 1) → E) (t : E), (∀ c : Fin r, c ≤ a → form (σ : E →+* E) J y (fun i => P i c.castSucc) = 0) → form (σ : E →+* E) J y y + t + σ t = 0 → (∀ c ∈ (dInv E (r - a.val))⁻¹, c • y ∈ Λ) → t ∈ dInv E (2 * (r - a.val)) → rowE (σ : E →+* E) J (fun i => P i a.castSucc) y t ∈ GN (σ : E →+* E) J Λ P := by
  intro F E _ _ _ _ _ σ k r J Λ P f T A s hV a y t hyc hyt hyΛ htI
  obtain ⟨hcm, -, hJ, hΛ, hP, -, htup, -⟩ := hV
  set σ' : E →+* E := (σ : E →+* E) with hσ'
  have hσ : ∀ x, σ' (σ' x) = x := by
    intro x
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply τ.injective
    have h := hcm.2.2.2 τ
    simp only [hσ', AlgHom.coe_toRingHom, h, star_star]
  have hJ' : ∀ i j, σ' (J j i) = J i j := hJ.1
  have hyt' : form σ' J y y + t + σ' t = 0 := hyt
  set e : Fin (2 * r + k + 1) → E := fun i => P i a.castSucc with he_def
  set 𝔞 : FractionalIdeal (𝓞 E)⁰ E := dInv E (r - a.val) with h𝔞
  have heb : ∀ b c : Fin r, form σ' J (fun i => P i b.castSucc) (fun i => P i c.castSucc) = 0 := by
    intro b c
    rw [form_col_col, hP.2, TF, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (Fin.castSucc_ne_last c)
  have hee : form σ' J e e = 0 := heb a a
  have hye : form σ' J y e = 0 := hyc a le_rfl
  have hyb : ∀ b : Fin r, b ≤ a → form σ' J (fun i => P i b.castSucc) y = 0 := by
    intro b hb
    rw [form_herm σ' J hσ hJ', hyc b hb, map_zero]
  have h0 : 𝔞 ≠ 0 := dInv_ne_zero _
  have hs : Stab σ' 𝔞 := stab_dInv hσ _
  have he𝔞 : ∀ c ∈ 𝔞, c • e ∈ Λ := by
    intro c hc
    refine htup (Submodule.subset_span ⟨Fin.castAdd r a.castSucc, c, ?_, ?_⟩)
    · rw [frameDualTupleIdeals_castAdd]; exact hc
    · funext i
      simp [sideM, he_def]
  have ht2 : t ∈ 𝔞 * 𝔞 := by
    rw [h𝔞, dInv, ← pow_add, ← two_mul]
    exact htI
  refine ⟨⟨isUn_of_form σ' J _ (form_rowE hσ hJ' hee hye hyt'), ?_, ?_⟩, ?_⟩
  · refine ⟨Matrix.of fun i j => (if i = j then 1 else 0) -
        (if i = a then form σ' J (fun l => P l j.castSucc) y else 0), ?_, ?_⟩
    · intro i j
      refine ⟨fun hji => ?_, fun hij => ?_⟩
      · have hne : i ≠ j := (ne_of_lt hji).symm
        by_cases hia : i = a
        · subst hia
          simp [hne, hyb j (le_of_lt hji)]
        · simp [hne, hia]
      · subst hij
        by_cases hia : i = a
        · subst hia
          simp [hyb i le_rfl]
        · simp [hia]
    · ext l j
      change (rowE σ' J e y t *ᵥ fun m => P m j.castSucc) l = ∑ i : Fin r, P l i.castSucc *
        ((if i = j then 1 else 0) - (if i = a then form σ' J (fun l => P l j.castSucc) y else 0))
      rw [rowE_mulVec, heb j a]
      simp only [Matrix.of_apply, eOf, Matrix.submatrix_apply, id, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, he_def]
      ring
  · intro v hv
    have hve : form σ' J v e = 0 := by
      have := congrFun hv a
      rw [← Matrix.mulVec_mulVec] at this
      simpa [form, cT, mulVec, dotProduct, eOf, he_def] using this
    refine ⟨Pi.single a (-form σ' J v y), ?_⟩
    rw [rowE_mulVec, hve, Matrix.mulVec_single]
    ext l
    simp [eOf, he_def] <;> ring
  · apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact rowE_mem hσ hΛ h0 hs he𝔞 hyΛ ht2 hv
    · intro v hv
      have hy' : ∀ c ∈ 𝔞⁻¹, c • (-y) ∈ Λ := fun c hc => by
        rw [smul_neg]; exact Λ.neg_mem (hyΛ c hc)
      refine ⟨rowE σ' J e (-y) (σ' t) *ᵥ v, rowE_mem hσ hΛ h0 hs he𝔞 hy' (hs.mul hs t ht2) hv, ?_⟩
      exact rowE_inv hσ hJ' hee hye hyt' v
end GlobalTheory.SnMass.VolN.RowIso
