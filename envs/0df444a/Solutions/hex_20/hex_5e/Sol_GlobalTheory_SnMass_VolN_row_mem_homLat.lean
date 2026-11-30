-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.row_mem_homLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:02:40.271801+00:00
-- url     : https://prove2.me/submissions/3daeb1d9-a599-4d68-b485-21e4582b5a37

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Theorems.hex_63.hex_e7.Thm_P2M_GlobalTheory_SnMass_VolN_form_smul_left__355df9c79b52
import Theorems.hex_c9.hex_47.Thm_GlobalTheory_SnMass_VolN_form_conj
import Theorems.hex_dd.hex_dc.Thm_P2M_GlobalTheory_SnMass_VolN_pairM_apply__d4ba185aadd9
import Theorems.hex_27.hex_06.Thm_GlobalTheory_SnMass_VolN_projF_orth
import Theorems.hex_e9.hex_20.Thm_GlobalTheory_SnMass_VolN_projF_mem
import Theorems.hex_94.hex_1c.Thm_GlobalTheory_SnMass_VolN_herm_model
import Theorems.hex_37.hex_2f.Thm_P2M_GlobalTheory_SnMass_VolN_herm_smul_right__83f74ce50fd4
import Theorems.hex_42.hex_39.Thm_GlobalTheory_SnMass_VolN_herm_bvec_right
import Theorems.hex_6d.hex_99.Thm_GlobalTheory_SnMass_VolN_mulVec_esI
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_30.hex_8e.Thm_GlobalTheory_SnMass_FrameDual_dInv_ne_zero
import Theorems.hex_ab.hex_6f.Thm_GlobalTheory_SnMass_FrameDual_frameDualTupleIdeals_castAdd
import Theorems.hex_37.hex_a1.Thm_GlobalTheory_SnMass_FrameDual_frameDualTupleIdeals_natAdd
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
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors
namespace GlobalTheory.SnMass.VolN
namespace _root_.GlobalTheory.SnMass.VolN
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ)
    (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E)
    (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E)
    (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F)
    (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ),
    _root_.GlobalTheory.SnMass.VolN.IsVolData σ J Λ P f T A s →
      ∀ γ ∈ _root_.GlobalTheory.SnMass.VolN.GN (σ : E →+* E) J Λ P, ∀ a : Fin r,
        (fun w (l : Fin (k + 1)) => _root_.GlobalTheory.SnMass.VolN.gM A γ w (_root_.Formalism.QuantumDeterminants.eI k r a) (_root_.Formalism.QuantumDeterminants.wI k r l)) ∈
          _root_.GlobalTheory.SnMass.VolN.homLat (σ : E →+* E) J Λ P f A (_root_.GlobalTheory.SgGlob.dInv E (r - a.val)) (s a) := by
  intro F E _ _ _ _ _ σ k r J Λ P f T A s hV γ hγ a
  obtain ⟨⟨-, -, -, hτ⟩, -, ⟨hJh, hJdet⟩, hSD, ⟨-, hPP⟩, ⟨hfP, hff⟩, hSpan, hModel, hs, hAd⟩ := hV
  obtain ⟨⟨hγiso, -, -⟩, hγΛ⟩ := hγ
  have hσ : ∀ x, (σ : E →+* E) ((σ : E →+* E) x) = x := by
    intro x
    apply (Classical.arbitrary (InfinitePlace E)).embedding.injective
    simp only [AlgHom.coe_toRingHom, hτ, star_star]
  have hee : ∀ c d, _root_.GlobalTheory.SgAlg.form (σ : E →+* E) J (fun i => P i (Fin.castSucc c))
      (fun i => P i (Fin.castSucc d)) = 0 := by
    intro c d
    have h := congrFun (congrFun hPP d.castSucc) c.castSucc
    rw [_root_.GlobalTheory.SnMass.VolN.pairM_apply'] at h
    refine h.trans ?_
    simp [_root_.GlobalTheory.SgAlg.TF, Matrix.diagonal_apply, Fin.castSucc_ne_last]
  have hgg : ∀ c d, _root_.GlobalTheory.SgAlg.form (σ : E →+* E) J (fun i => f i c) (fun i => f i d) = 0 := by
    intro c d
    have h := congrFun (congrFun hff d) c
    rw [_root_.GlobalTheory.SnMass.VolN.pairM_apply'] at h
    exact h
  have hge : ∀ c d, _root_.GlobalTheory.SgAlg.form (σ : E →+* E) J (fun i => f i c)
      (fun i => P i (Fin.castSucc d)) = if c = d then 1 else 0 := by
    intro c d
    have h := congrFun (congrFun hfP d.castSucc) c
    rw [_root_.GlobalTheory.SnMass.VolN.pairM_apply', Matrix.of_apply] at h
    simp only [Fin.castSucc_inj] at h
    refine h.trans ?_
    by_cases hcd : c = d
    · subst hcd; simp
    · simp [hcd, Ne.symm hcd]
  have heg : ∀ c d, _root_.GlobalTheory.SgAlg.form (σ : E →+* E) J (fun i => P i (Fin.castSucc c))
      (fun i => f i d) = if c = d then 1 else 0 := by
    intro c d
    rw [← _root_.GlobalTheory.SnMass.VolN.form_conj (σ : E →+* E) J hσ hJh, hge]
    by_cases hcd : c = d
    · subst hcd; simp
    · simp [hcd, Ne.symm hcd]
  have hdet : IsUnit γ.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => hJdet ?_
    have h := congrArg Matrix.det hγiso
    rwa [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, eq_comm] at h
  have hinvΛ : ∀ v ∈ Λ, γ⁻¹ *ᵥ v ∈ Λ := by
    intro v hv
    unfold _root_.GlobalTheory.SgGlob.latMap at hγΛ
    rw [← hγΛ] at hv
    obtain ⟨u', hu', rfl⟩ := hv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul γ hdet] using hu'
  have hΛ : ∀ v ∈ Λ, ∀ w ∈ Λ, _root_.GlobalTheory.SgAlg.form (σ : E →+* E) J v w ∈
      (algebraMap (𝓞 E) E).range := fun v hv => (hSD.2 v).1 hv
  have he : ∀ c, ∀ x ∈ _root_.GlobalTheory.SgGlob.dInv E (r - c.val),
      x • (fun i => P i (Fin.castSucc c)) ∈ Λ := by
    intro c x hx
    apply hSpan
    unfold _root_.GlobalTheory.SnMass.tupLat
    refine Submodule.subset_span ⟨Fin.castAdd r c.castSucc, x, by rwa [_root_.GlobalTheory.SnMass.FrameDual.frameDualTupleIdeals_castAdd], ?_⟩
    ext i
    simp [_root_.GlobalTheory.SnMass.sideM]
  have hg : ∀ c, ∀ x ∈ (_root_.GlobalTheory.SgGlob.dInv E (r - c.val))⁻¹, x • (fun i => f i c) ∈ Λ := by
    intro c x hx
    apply hSpan
    unfold _root_.GlobalTheory.SnMass.tupLat
    refine Submodule.subset_span ⟨Fin.natAdd (r + 1) c, x, by rwa [_root_.GlobalTheory.SnMass.FrameDual.frameDualTupleIdeals_natAdd], ?_⟩
    ext i
    simp [_root_.GlobalTheory.SnMass.sideM]
  set u : Fin (2 * r + k + 1) → E := γ⁻¹ *ᵥ (fun i => f i a) with hu
  have hγu : γ *ᵥ u = fun i => f i a := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv γ hdet, Matrix.one_mulVec]
  set t : Fin (2 * r + k + 1) → E := _root_.GlobalTheory.SnMass.VolN.projF (σ : E →+* E) J
    (fun c i => P i (Fin.castSucc c)) (fun c i => f i c) u with ht
  unfold _root_.GlobalTheory.SnMass.VolN.homLat _root_.GlobalTheory.SnMass.VolN.midLat
  simp only [Set.mem_setOf_eq]
  refine ⟨t, ⟨fun b => _root_.GlobalTheory.SnMass.VolN.projF_orth _ J _ _ hee hgg hge heg u b,
    fun c hc => ?_⟩, fun w l => ?_⟩
  · have hsm : c • t = _root_.GlobalTheory.SnMass.VolN.projF (σ : E →+* E) J
        (fun c i => P i (Fin.castSucc c)) (fun c i => f i c) (c • u) := by
      simp only [ht, _root_.GlobalTheory.SnMass.VolN.projF, smul_sub, Finset.smul_sum, smul_smul,
        _root_.GlobalTheory.SnMass.VolN.form_smul_left']
    rw [hsm]
    refine _root_.GlobalTheory.SnMass.VolN.projF_mem _ J hσ hΛ
      (fun c => _root_.GlobalTheory.SgGlob.dInv E (r - c.val)) (fun c => _root_.GlobalTheory.SnMass.FrameDual.dInv_ne_zero _)
      (fun c => _root_.GlobalTheory.SnMass.FrameDual.stab_dInv hσ _) _ _ he hg ?_
    rw [hu, ← Matrix.mulVec_smul]
    exact hinvΛ _ (hg a c hc)
  · set τ := w.embedding with hτdef
    have hAJ : (A w)ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r * A w = J.map τ := hModel w
    have hAdet : IsUnit (A w).det := by
      refine isUnit_iff_ne_zero.mpr fun h0 => hJdet ?_
      have h := congrArg Matrix.det hAJ
      rw [Matrix.det_mul, h0, mul_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_comm,
        map_eq_zero] at h
      exact h
    have hγτ : (γ.map τ)ᴴ * J.map τ * γ.map τ = J.map τ := by
      have hc : (γ.map τ)ᴴ = (_root_.GlobalTheory.SgAlg.cT (σ : E →+* E) γ).map τ := by
        ext i j
        simp [_root_.GlobalTheory.SgAlg.cT, Matrix.conjTranspose_apply, hτ]
      rw [hc, ← Matrix.map_mul, ← Matrix.map_mul, hγiso]
    have hτu : γ.map τ *ᵥ (fun i => τ (u i)) = fun i => τ (f i a) := by
      ext i
      have h := RingHom.map_mulVec τ γ u i
      rw [hγu] at h
      exact h.symm
    have hsa : ((s a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hs a).ne'
    have h1 := fun c => (hAd w c).1
    have h2 := fun c => (hAd w c).2
    simp only [← hτdef] at h1 h2
    have hz1 : ∀ c, _root_.Formalism.QuantumDeterminants.Hpk k r (_root_.Formalism.QuantumDeterminants.eI k r c) (_root_.Formalism.QuantumDeterminants.wI k r l) = 0 := by
      intro c
      simp only [_root_.Formalism.QuantumDeterminants.Hpk, _root_.Formalism.QuantumDeterminants.eI, _root_.Formalism.QuantumDeterminants.wI, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hz2 : ∀ c, _root_.Formalism.QuantumDeterminants.Hpk k r (_root_.Formalism.QuantumDeterminants.esI k r c) (_root_.Formalism.QuantumDeterminants.wI k r l) = 0 := by
      intro c
      simp only [_root_.Formalism.QuantumDeterminants.Hpk, _root_.Formalism.QuantumDeterminants.esI, _root_.Formalism.QuantumDeterminants.wI, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hvec : (fun i => τ (t i)) = (fun i => τ (u i))
        - ∑ c, τ (_root_.GlobalTheory.SgAlg.form (σ : E →+* E) J u (fun i => f i c)) •
            (fun i => τ (P i (Fin.castSucc c)))
        - ∑ c, τ (_root_.GlobalTheory.SgAlg.form (σ : E →+* E) J u (fun i => P i (Fin.castSucc c))) •
            (fun i => τ (f i c)) := by
      ext i
      simp [ht, _root_.GlobalTheory.SnMass.VolN.projF, Finset.sum_apply, map_sum]
    have hproj : _root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk k r) (_root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l)) (A w *ᵥ fun i => τ (u i)) =
        _root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk k r) (_root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l)) (A w *ᵥ fun i => τ (t i)) := by
      rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, h1, h2]
      simp [_root_.Formalism.QuantumDeterminants.herm, _root_.Formalism.QuantumDeterminants.bvec, star_sub, sub_dotProduct, star_sum, sum_dotProduct, star_smul,
        smul_dotProduct, Matrix.mulVec_single_one, hz1, hz2]
    calc _root_.GlobalTheory.SnMass.VolN.gM A γ w (_root_.Formalism.QuantumDeterminants.eI k r a) (_root_.Formalism.QuantumDeterminants.wI k r l)
        = ((A w * γ.map τ * (A w)⁻¹) *ᵥ _root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l)) (_root_.Formalism.QuantumDeterminants.eI k r a) := by
          simp [_root_.GlobalTheory.SnMass.VolN.gM, _root_.Formalism.QuantumDeterminants.bvec, Matrix.mulVec_single_one, τ]
      _ = _root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk k r) ((A w * γ.map τ * (A w)⁻¹) *ᵥ _root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l))
            (_root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.esI k r a)) := by
          exact (_root_.GlobalTheory.SnMass.VolN.mulVec_esI k r a _).trans
            (_root_.GlobalTheory.SnMass.VolN.herm_bvec_right _ _ _).symm
      _ = _root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk k r) (A w *ᵥ (γ.map τ *ᵥ ((A w)⁻¹ *ᵥ _root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l))))
            (((s a : ℝ) : ℂ) • (A w *ᵥ fun i => τ (f i a))) := by
          rw [h2, smul_smul, mul_inv_cancel₀ hsa, one_smul, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((s a : ℝ) : ℂ) * _root_.Formalism.QuantumDeterminants.herm (J.map τ) (γ.map τ *ᵥ ((A w)⁻¹ *ᵥ _root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l)))
            (fun i => τ (f i a)) := by
          rw [_root_.GlobalTheory.SnMass.VolN.herm_smul_right', _root_.GlobalTheory.SnMass.VolN.herm_model hAJ,
            Complex.star_def, Complex.conj_ofReal]
      _ = ((s a : ℝ) : ℂ) * _root_.Formalism.QuantumDeterminants.herm (J.map τ) ((A w)⁻¹ *ᵥ _root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l))
            (fun i => τ (u i)) := by
          rw [← hτu, _root_.GlobalTheory.SnMass.VolN.herm_model hγτ]
      _ = ((s a : ℝ) : ℂ) * _root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk k r) (_root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l))
            (A w *ᵥ fun i => τ (u i)) := by
          rw [← hAJ, ← _root_.GlobalTheory.SnMass.VolN.herm_model (H := _root_.Formalism.QuantumDeterminants.Hpk k r) (B := A w) rfl,
            Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mulVec]
      _ = ((s a : ℝ) : ℂ) * _root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk k r) (_root_.Formalism.QuantumDeterminants.bvec (_root_.Formalism.QuantumDeterminants.wI k r l))
            (A w *ᵥ fun i => τ (t i)) := by
          rw [hproj]
end _root_.GlobalTheory.SnMass.VolN
end GlobalTheory.SnMass.VolN
