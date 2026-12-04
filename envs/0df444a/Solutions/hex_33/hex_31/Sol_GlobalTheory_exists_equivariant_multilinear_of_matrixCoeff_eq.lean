-- Prove2me | solution 1 for GlobalTheory.exists_equivariant_multilinear_of_matrixCoeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:33.692252+00:00
-- url     : https://prove2.me/submissions/a8e8caf8-63c9-4194-9faa-fb069c110681

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_b0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivariantMultilinearOfMatrixCoeffEqUnita
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_eq_zero_of_mem_closure_span_of_inner_eq_zero
import Theorems.hex_e4.hex_63.Thm_GlobalTheory_exists_continuousMultilinearMap_of_inner_eq_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
set_option maxHeartbeats 800000
namespace GlobalTheory
theorem _root_.solution :
    ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Hm : ι → Mt n) (H : ι → Type) [∀ τ, NormedAddCommGroup (H τ)] [∀ τ, InnerProductSpace ℂ (H τ)] [∀ τ, CompleteSpace (H τ)] (σ : ∀ τ, Mt n → (H τ →L[ℂ] H τ)) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (ρ : (ι → Mt n) → (K →L[ℂ] K)) (v : ∀ τ, H τ) (k : K), (∀ τ, (Hm τ).det ≠ 0 ∧ IsURepOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ τ) ∧ IsIrredOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ τ) ∧ ‖v τ‖ = 1) → ρ 1 = 1 → (∀ u ∈ UG Hm, ∀ u' ∈ UG Hm, ρ (u * u') = ρ u * ρ u') → (∀ u ∈ UG Hm, ∀ y, ‖ρ u y‖ = ‖y‖) → (∀ u ∈ UG Hm, ⟪k, ρ u k⟫_ℂ = ((‖k‖ ^ 2 : ℝ) : ℂ) * ∏ τ, ⟪v τ, σ τ (u τ) (v τ)⟫_ℂ) → ∃ Φ : ContinuousMultilinearMap ℂ H K, Φ v = k ∧ (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (Hm τ), ∀ y, Φ (Function.update y τ (σ τ g (y τ))) = ρ (Pi.mulSingle τ g) (Φ y)) ∧ ∀ y, Φ y ∈ closure (Submodule.span ℂ {z | ∃ u ∈ UG Hm, z = ρ u k} : Set K) := by
  intro n ι _ _ Hm H _ _ _ σ K _ _ _ ρ v k hσ hρ1 hρm hρn hco
  have hone : ∀ τ, (1 : Mt n) ∈ Formalism.QuantumDeterminants.UH (Hm τ) := fun τ => by simp [Formalism.QuantumDeterminants.UH]
  have hmul : ∀ τ, ∀ a ∈ Formalism.QuantumDeterminants.UH (Hm τ), ∀ b ∈ Formalism.QuantumDeterminants.UH (Hm τ), a * b ∈ Formalism.QuantumDeterminants.UH (Hm τ) := by
    intro τ a ha b hb
    simp only [Formalism.QuantumDeterminants.UH, Set.mem_setOf_eq] at ha hb ⊢
    rw [conjTranspose_mul]
    calc bᴴ * aᴴ * Hm τ * (a * b) = bᴴ * (aᴴ * Hm τ * a) * b := by simp only [Matrix.mul_assoc]
      _ = Hm τ := by rw [ha, hb]
  have hinv : ∀ τ, ∀ a ∈ Formalism.QuantumDeterminants.UH (Hm τ), ∃ b ∈ Formalism.QuantumDeterminants.UH (Hm τ), a * b = 1 := by
    intro τ a ha
    simp only [Formalism.QuantumDeterminants.UH, Set.mem_setOf_eq] at ha ⊢
    have hd : IsUnit a.det := by
      have := congrArg Matrix.det ha
      rw [det_mul, det_mul] at this
      refine isUnit_iff_ne_zero.2 fun h => (hσ τ).1 ?_
      rw [← this, h, mul_zero]
    refine ⟨a⁻¹, ?_, Matrix.mul_nonsing_inv a hd⟩
    calc a⁻¹ᴴ * Hm τ * a⁻¹ = a⁻¹ᴴ * (aᴴ * Hm τ * a) * a⁻¹ := by rw [ha]
      _ = (a * a⁻¹)ᴴ * Hm τ * (a * a⁻¹) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Hm τ := by rw [Matrix.mul_nonsing_inv a hd]; simp
  have hσ1 : ∀ τ, σ τ 1 = 1 := fun τ => (hσ τ).2.1.1.1
  have hσm : ∀ τ, ∀ a ∈ Formalism.QuantumDeterminants.UH (Hm τ), ∀ b ∈ Formalism.QuantumDeterminants.UH (Hm τ), σ τ (a * b) = σ τ a * σ τ b :=
    fun τ => (hσ τ).2.1.1.2
  have hσi : ∀ τ, ∀ a ∈ Formalism.QuantumDeterminants.UH (Hm τ), ∀ p q, ⟪σ τ a p, σ τ a q⟫_ℂ = ⟪p, q⟫_ℂ := fun τ a ha =>
    (LinearMap.norm_map_iff_inner_map_map (σ τ a)).1 ((hσ τ).2.1.2.1 a ha)
  have hρi : ∀ a ∈ UG Hm, ∀ p q, ⟪ρ a p, ρ a q⟫_ℂ = ⟪p, q⟫_ℂ := fun a ha =>
    (LinearMap.norm_map_iff_inner_map_map (ρ a)).1 (hρn a ha)

  have hdiv : ∀ a ∈ UG Hm, ∀ b ∈ UG Hm, ∃ d ∈ UG Hm, a * d = b := by
    intro a ha b hb
    choose a' h1 h2 using fun τ => hinv τ (a τ) (ha τ)
    refine ⟨a' * b, fun τ => hmul τ _ (h1 τ) _ (hb τ), funext fun τ => ?_⟩
    simp only [Pi.mul_apply]
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  let e : ∀ τ, Formalism.QuantumDeterminants.UH (Hm τ) → H τ := fun τ g => σ τ g (v τ)
  let f : (∀ τ, Formalism.QuantumDeterminants.UH (Hm τ)) → K := fun a => ρ (fun τ => a τ) k
  have hrange : Set.range f = {z | ∃ u ∈ UG Hm, z = ρ u k} := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun τ => a τ, fun τ => (a τ).2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨fun τ => ⟨u τ, hu τ⟩, rfl⟩
  have hd : ∀ τ, Dense (Submodule.span ℂ (Set.range (e τ)) : Set (H τ)) := by
    intro τ
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    have hst : ∀ g ∈ Formalism.QuantumDeterminants.UH (Hm τ), ∀ w ∈ (Submodule.span ℂ (Set.range (e τ))).topologicalClosure,
        σ τ g w ∈ (Submodule.span ℂ (Set.range (e τ))).topologicalClosure := by
      intro g hg w hw
      refine map_mem_closure (σ τ g).continuous hw fun p hp => ?_
      have : Submodule.span ℂ (Set.range (e τ)) ≤
          (Submodule.span ℂ (Set.range (e τ))).comap (σ τ g).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        refine Submodule.subset_span ⟨⟨g * b, hmul τ _ hg _ b.2⟩, ?_⟩
        simp only [e]
        rw [hσm τ _ hg _ b.2]; rfl
      exact this hp
    refine ((hσ τ).2.2.1 _ (Submodule.isClosed_topologicalClosure _) hst).resolve_left fun h => ?_
    have hv : v τ ∈ (Submodule.span ℂ (Set.range (e τ))).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨1, hone τ⟩, by simp [e, hσ1]⟩)
    rw [h, Submodule.mem_bot] at hv
    have := (hσ τ).2.2.2
    rw [hv, norm_zero] at this
    exact zero_ne_one this
  have hf : ∀ a b, ⟪f a, f b⟫_ℂ = ((‖k‖ ^ 2 : ℝ) : ℂ) * ∏ τ, ⟪e τ (a τ), e τ (b τ)⟫_ℂ := by
    intro a b
    have ha : (fun τ => (a τ : Mt n)) ∈ UG Hm := fun τ => (a τ).2
    obtain ⟨d, hdm, hd⟩ := hdiv _ ha (fun τ => (b τ : Mt n)) (fun τ => (b τ).2)
    simp only [f, e]
    rw [← hd, hρm _ ha _ hdm, ContinuousLinearMap.mul_apply, hρi _ ha, hco d hdm]
    congr 1
    refine Finset.prod_congr rfl fun τ _ => ?_
    have : (b τ : Mt n) = a τ * d τ := (congrFun hd τ).symm
    rw [this, hσm τ _ (a τ).2 _ (hdm τ), ContinuousLinearMap.mul_apply, hσi τ _ (a τ).2]
  obtain ⟨Φ, hΦ⟩ := exists_continuousMultilinearMap_of_inner_eq_prod e f _ hd hf
  have hmem : ∀ y, Φ y ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure := fun y => (hΦ y).1
  have hk : f (fun τ => ⟨1, hone τ⟩) = k := by
    change ρ 1 k = k
    rw [hρ1]; rfl
  refine ⟨Φ, ?_, fun τ g hg y => ?_, fun y => hrange ▸ (hΦ y).1⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_mem_closure_span_of_inner_eq_zero (s := Set.range f)
      (Submodule.sub_mem _ (hmem _) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, hk⟩))) ?_
    rintro _ ⟨a, rfl⟩
    rw [inner_sub_right, (hΦ v).2, ← hk, hf, hk]
    simp [e, hσ1]
  · have hs : (Pi.mulSingle τ g : ι → Mt n) ∈ UG Hm := by
      intro τ'
      by_cases h : τ' = τ
      · subst h; simpa using hg
      · rw [Pi.mulSingle_eq_of_ne h]; exact hone τ'
    have hst : ρ (Pi.mulSingle τ g) (Φ y) ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure := by
      refine map_mem_closure (ρ _).continuous (hmem y) fun p hp => ?_
      have : Submodule.span ℂ (Set.range f) ≤
          (Submodule.span ℂ (Set.range f)).comap (ρ (Pi.mulSingle τ g)).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        have hb : (fun τ => (b τ : Mt n)) ∈ UG Hm := fun τ => (b τ).2
        refine Submodule.subset_span ?_
        rw [hrange]
        have hsb : ((Pi.mulSingle τ g : ι → Mt n) * fun τ => (b τ : Mt n)) ∈ UG Hm := by
          intro τ'
          rw [Pi.mul_apply]
          exact hmul τ' _ (hs τ') _ (hb τ')
        refine ⟨_, hsb, ?_⟩
        rw [hρm _ hs _ hb]; rfl
      exact this hp
    rw [← sub_eq_zero]
    refine eq_zero_of_mem_closure_span_of_inner_eq_zero (s := Set.range f)
      (Submodule.sub_mem _ (hmem _) hst) ?_
    rintro _ ⟨a, rfl⟩
    have ha : (fun τ => (a τ : Mt n)) ∈ UG Hm := fun τ => (a τ).2
    obtain ⟨d, hdm, hd⟩ := hdiv _ hs _ ha
    have h1 : f a = ρ (Pi.mulSingle τ g) (f fun τ => ⟨d τ, hdm τ⟩) := by
      simp only [f]
      rw [← hd, hρm _ hs _ hdm]; rfl
    rw [inner_sub_right, (hΦ _).2, h1, hρi _ hs, (hΦ _).2, sub_eq_zero]
    congr 1
    refine Finset.prod_congr rfl fun τ' _ => ?_
    have h2 : (a τ' : Mt n) = (Pi.mulSingle τ g : ι → Mt n) τ' * d τ' := (congrFun hd τ').symm
    simp only [e]
    rw [h2]
    by_cases h : τ' = τ
    · subst h
      rw [Pi.mulSingle_eq_same, Function.update_self, hσm _ _ hg _ (hdm _), ContinuousLinearMap.mul_apply, hσi _ _ hg]
    · rw [Pi.mulSingle_eq_of_ne h, Function.update_of_ne h, Matrix.one_mul]
end GlobalTheory
