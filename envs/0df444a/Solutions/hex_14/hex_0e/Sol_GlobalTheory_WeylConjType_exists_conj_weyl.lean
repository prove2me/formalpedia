-- Prove2me | solution 1 for GlobalTheory.WeylConjType.exists_conj_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:02:22.696651+00:00
-- url     : https://prove2.me/submissions/71e7d433-3c8e-448b-a6d8-66f3cbfea821

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorProperties
import Definitions.hex_9b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitaryStatement
import Definitions.hex_ea.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNormStatement
import Definitions.hex_6a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjCoefficientsWeylModuleRowActNormFockStatement
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantPosDefFormEqSmulInnerOfIrreducibleStatement
import Definitions.hex_fc.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitaryStatement
import Definitions.hex_04.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearIsometryCompactUnitaryTypeWeylMo
import Theorems.hex_74.hex_33.Thm_GlobalTheory_WeylConjType_mem_UJset_of_unitary
import Theorems.hex_38.hex_f7.Thm_GlobalTheory_WeylConjType_transpose_mem_unitary
import Theorems.hex_df.hex_d1.Thm_GlobalTheory_WeylConjType_star_det_of_unitary
import Theorems.hex_79.hex_68.Thm_GlobalTheory_WeylConjType_detPow_glOf
import Theorems.hex_98.hex_21.Thm_GlobalTheory_WeylConjType_conjL_conjL
import Theorems.hex_63.hex_c0.Thm_GlobalTheory_WeylConjType_fockF_ext_real
import Theorems.hex_70.hex_31.Thm_GlobalTheory_WeylConjType_normFock_unitary
import Theorems.hex_6f.hex_1f.Thm_Formalism_E_fockHerm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ab.hex_10.Thm_Formalism_GradedWeylDivisibility_fockHerm
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fc.hex_dd.Thm_GlobalTheory_FockTen_fockF_extremal_ne
import Theorems.hex_83.hex_8e.Thm_GlobalTheory_T_conj_coefficients_weylModule_rowAct_normFock
import Theorems.hex_22.hex_86.Thm_GlobalTheory_T_delSq_unitary_stable_and_irreducible
import Theorems.hex_53.hex_03.Thm_GlobalTheory_T_exists_harishChandraType_dualWeylModuleFockNorm
import Theorems.hex_a9.hex_6d.Thm_GlobalTheory_T_exists_intertwiner_of_same_harishChandraParam_unitary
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
import Theorems.hex_19.hex_00.Thm_P2M_GlobalTheory_T_invariant_posDef_form_eq_smul_inner_of_irreducible__0377cd00b196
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


section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
noncomputable section
namespace GlobalTheory.WeylConjType
open MvPolynomial
private theorem extremal_ne_zero' {k : ℕ} (lam : DomWeight k) : extremal ℂ k lam ≠ 0 := by
  intro h
  apply GlobalTheory.FockTen.fockF_extremal_ne lam
  rw [h]
  simp [Formalism.REAL.fockF]
private theorem fockF_eq_sum_coeff_mul_star {σ : Type} (f g : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ))
    (hS : f.support ⊆ S) :
    Formalism.REAL.fockF f g =
      ∑ m ∈ S, f.coeff m * star (g.coeff m) * ((∏ i ∈ m.support, (m i).factorial : ℕ) : ℂ) := by
  unfold Formalism.REAL.fockF
  apply Finset.sum_subset hS
  intro m _ hm
  simp only [MvPolynomial.mem_support_iff, not_not] at hm
  simp [hm]
private theorem fockF_add_left' {σ : Type} (f f' g : MvPolynomial σ ℂ) :
    Formalism.REAL.fockF (f + f') g = Formalism.REAL.fockF f g + Formalism.REAL.fockF f' g := by
  classical
  rw [fockF_eq_sum_coeff_mul_star (f + f') g (f.support ∪ f'.support) MvPolynomial.support_add,
    fockF_eq_sum_coeff_mul_star f g (f.support ∪ f'.support) (fun x hx => Finset.mem_union_left _ hx),
    fockF_eq_sum_coeff_mul_star f' g (f.support ∪ f'.support) (fun x hx => Finset.mem_union_right _ hx),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  ring
private theorem fockF_smul_left_eq_mul {σ : Type} (c : ℂ) (f g : MvPolynomial σ ℂ) :
    Formalism.REAL.fockF (c • f) g = c * Formalism.REAL.fockF f g := by
  classical
  rw [fockF_eq_sum_coeff_mul_star (c • f) g f.support MvPolynomial.support_smul,
    fockF_eq_sum_coeff_mul_star f g f.support (subset_refl _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  ring
private theorem fockF_add_right' {σ : Type} (f g g' : MvPolynomial σ ℂ) :
    Formalism.REAL.fockF f (g + g') = Formalism.REAL.fockF f g + Formalism.REAL.fockF f g' := by
  unfold Formalism.REAL.fockF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, star_add]
  ring
private theorem fockF_smul_right' {σ : Type} (c : ℂ) (f g : MvPolynomial σ ℂ) :
    Formalism.REAL.fockF f (c • g) = star c * Formalism.REAL.fockF f g := by
  unfold Formalism.REAL.fockF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, star_mul']
  ring
private theorem normFock_add_left' {k : ℕ} (lam : DomWeight k) (f f' g : MvPolynomial (Fin k × Fin k) ℂ) :
    normFock lam (f + f') g = normFock lam f g + normFock lam f' g := by
  unfold normFock
  rw [fockF_add_left', add_div]
private theorem normFock_smul_left' {k : ℕ} (lam : DomWeight k) (c : ℂ) (f g : MvPolynomial (Fin k × Fin k) ℂ) :
    normFock lam (c • f) g = c * normFock lam f g := by
  unfold normFock
  rw [fockF_smul_left_eq_mul, mul_div_assoc]
private theorem normFock_add_right {k : ℕ} (lam : DomWeight k) (f g g' : MvPolynomial (Fin k × Fin k) ℂ) :
    normFock lam f (g + g') = normFock lam f g + normFock lam f g' := by
  unfold normFock
  rw [fockF_add_right', add_div]
private theorem normFock_smul_right {k : ℕ} (lam : DomWeight k) (c : ℂ) (f g : MvPolynomial (Fin k × Fin k) ℂ) :
    normFock lam f (c • g) = star c * normFock lam f g := by
  unfold normFock
  rw [fockF_smul_right', mul_div_assoc]
private theorem map_starRingEnd_smul {σ : Type} (c : ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.map (starRingEnd ℂ) (c • p) = starRingEnd ℂ c • MvPolynomial.map (starRingEnd ℂ) p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
end GlobalTheory.WeylConjType
namespace GlobalTheory.WeylConjType
end GlobalTheory.WeylConjType
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.WeylConjType
namespace GlobalTheory.WeylConjType
theorem _root_.solution : ∀ (k n : ℕ) (h : k = n) (lam : DomWeight n) (u : Fin k → ℝ), (∀ i : Fin k, u i = (lam.w (Fin.cast h i) : ℝ) + ((rhoVec k i : ℚ) : ℝ)) → ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (π : Matrix (Fin k) (Fin k) ℂ → (W →L[ℂ] W)), IsHCTypeU k u π → ∃ j : W →ₗ⋆[ℂ] MvPolynomial (Fin n × Fin n) ℂ, (∀ ξ, j ξ ∈ delSq ℂ n lam) ∧ (∀ p ∈ delSq ℂ n lam, ∃ ξ, j ξ = p) ∧ (∀ ξ η, normFock lam (j η) (j ξ) = ⟪η, ξ⟫_ℂ) ∧ ∀ g ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ ξ, j (π (g.submatrix (Fin.cast h) (Fin.cast h)) ξ) = (g.det ^ (-lam.detShift)) • Formalism.GradedWeylDivisibility.rowAct ℂ gᴴ (j ξ) := by
  intro k n h lam u hu W _ _ π hπ
  subst h
  have hsub : ∀ g : Matrix (Fin k) (Fin k) ℂ, g.submatrix (Fin.cast rfl) (Fin.cast rfl) = g := by
    intro g
    ext i j
    simp
  simp only [hsub]
  have hufun : u = fun i => (lam.w i : ℝ) + ((rhoVec k i : ℚ) : ℝ) := by
    funext i
    rw [hu i]
    simp
  obtain ⟨hnt, hfd, hrep, hK⟩ := hπ
  obtain ⟨H, iN, iI, π0, e, hπ0, he_inj, he_mem, he_eq⟩ := GlobalTheory.T.exists_harishChandraType_dualWeylModuleFockNorm k lam
  have hπ0' : IsHCTypeU k u π0 := by
    rw [hufun]
    exact hπ0
  have hπ' : IsHCTypeU k u π := ⟨hnt, hfd, hrep, hK⟩
  obtain ⟨A, hA⟩ := GlobalTheory.T.exists_intertwiner_of_same_harishChandraParam_unitary k u W H π π0 hπ' hπ0'
  obtain ⟨hfin, hdn, hstab, hirr⟩ := GlobalTheory.T.delSq_unitary_stable_and_irreducible k lam
  obtain ⟨hcmem, hcrow, hcnf⟩ := GlobalTheory.T.conj_coefficients_weylModule_rowAct_normFock k lam

  obtain ⟨j0, hj0⟩ : ∃ j0 : W →ₗ[ℂ] MvPolynomial (Fin k × Fin k) ℂ, ∀ ξ, j0 ξ = e (A ξ) :=
    ⟨e.comp A.toLinearMap, fun _ => rfl⟩
  have hj0_eq : ∀ g ∈ unitaryGroup (Fin k) ℂ, ∀ ξ,
      j0 (π g ξ) = (g.det ^ lam.detShift) • Formalism.GradedWeylDivisibility.rowAct ℂ gᵀ (j0 ξ) := by
    intro g hg ξ
    rw [hj0, hj0, hA g hg, show π0 g = π0 ((glOf g hg : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) from rfl,
      he_eq (glOf g hg) hg]
    unfold sqAct
    rw [detPow_glOf]
    rfl
  have hj0_mem : ∀ ξ, j0 ξ ∈ delSq ℂ k lam := by
    intro ξ
    rw [hj0, hdn]
    exact he_mem _
  have hj0_inj : Function.Injective j0 := by
    intro x y hxy
    rw [hj0, hj0] at hxy
    exact A.injective (he_inj hxy)

  have hrange : LinearMap.range e = delSq ℂ k lam := by
    have hle : LinearMap.range e ≤ delSq ℂ k lam := by
      rintro p ⟨x, rfl⟩
      rw [hdn]
      exact he_mem x
    have hst : ∀ g ∈ unitaryGroup (Fin k) ℂ, ∀ p ∈ LinearMap.range e,
        Formalism.GradedWeylDivisibility.rowAct ℂ g p ∈ LinearMap.range e := by
      rintro g hg p ⟨x, rfl⟩
      have hgT := transpose_mem_unitary hg
      have h1 := he_eq (glOf gᵀ hgT) hgT x
      unfold sqAct at h1
      rw [detPow_glOf] at h1
      have h2 : ((glOf gᵀ hgT : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ)ᵀ = g := by
        show gᵀᵀ = g
        exact Matrix.transpose_transpose g
      rw [h2] at h1
      have hd : (gᵀ.det ^ lam.detShift) ≠ 0 := zpow_ne_zero _ (star_det_of_unitary hgT).2
      refine ⟨(gᵀ.det ^ lam.detShift)⁻¹ • π0 ((glOf gᵀ hgT : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) x, ?_⟩
      rw [map_smul e, h1, inv_smul_smul₀ hd]
    rcases hirr _ hle hst with h0 | h0
    · exfalso
      haveI : Nontrivial H := hπ0.1
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      have hex : e x ∈ LinearMap.range e := ⟨x, rfl⟩
      rw [h0, Submodule.mem_bot] at hex
      exact hx (he_inj (by rw [hex, map_zero]))
    · exact h0

  obtain ⟨B, hB⟩ : ∃ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, ∀ x y, B x y = normFock lam (j0 y) (j0 x) :=
    ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => normFock lam (j0 y) (j0 x))
      (fun x x' y => by simp only [map_add, normFock_add_right])
      (fun c x y => by simp only [map_smul, normFock_smul_right, starRingEnd_apply, smul_eq_mul])
      (fun x y y' => by simp only [map_add, normFock_add_left'])
      (fun c x y => by simp only [map_smul, normFock_smul_left', RingHom.id_apply, smul_eq_mul]),
      fun _ _ => rfl⟩
  haveI : FiniteDimensional ℂ W := hfd
  have hE := fockF_ext_real lam
  have hEim : (Formalism.REAL.fockF (extremal ℂ k lam) (extremal ℂ k lam)).im = 0 :=
    (Formalism.GradedWeylDivisibility.fockPos _ _ (extremal_ne_zero' lam)).2
  obtain ⟨c, hc, hcB⟩ := GlobalTheory.T.invariant_posDef_form_eq_smul_inner_of_irreducible' W (unitaryGroup (Fin k) ℂ) (fun i => π i.1) B
    (fun i v => hrep.2.1 i.1 (mem_UJset_of_unitary i.2) v)
    (fun S hS => hK.2.2.1 S le_top (fun g hg v hv => hS ⟨g, hg.1⟩ v hv))
    (fun i x y => by
      rw [hB, hB, hj0_eq i.1 i.2, hj0_eq i.1 i.2]
      exact normFock_unitary lam i.2 _ _ _)
    (fun x y => by
      rw [hB, hB]
      unfold normFock
      rw [star_div₀, ← Formalism.GradedWeylDivisibility.fockHerm _ (j0 y) (j0 x), hE.1])
    (fun x hx => by
      rw [hB]
      unfold normFock
      have hx0 : j0 x ≠ 0 := fun h0 => hx (hj0_inj (by rw [h0, map_zero]))
      obtain ⟨hp, hpim⟩ := Formalism.GradedWeylDivisibility.fockPos _ _ hx0
      rw [Complex.div_re, hpim, hEim, zero_mul, zero_div, add_zero]
      apply div_pos (mul_pos hp hE.2)
      exact Complex.normSq_pos.mpr (fun h0 => by rw [h0] at hE; simp at hE))
  have hcB' := hcB hnt

  have hsq : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  set r : ℂ := (((Real.sqrt c)⁻¹ : ℝ) : ℂ) with hr
  have hrs : starRingEnd ℂ r = r := Complex.conj_ofReal _
  have hrr0 : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  have hrR0 : (Real.sqrt c)⁻¹ * Real.sqrt c = 1 := inv_mul_cancel₀ hsq
  have hrr : r * star r * c = 1 := by
    rw [← starRingEnd_apply, hrs, hr]
    exact_mod_cast hrr0
  have hrR : r * (Real.sqrt c : ℂ) = 1 := by
    rw [hr]
    exact_mod_cast hrR0
  let j1 : W →ₗ[ℂ] MvPolynomial (Fin k × Fin k) ℂ := r • j0
  have hj1 : ∀ ξ, j1 ξ = r • j0 ξ := fun _ => rfl
  have hjapp : ∀ ξ, ((conjL (Fin k × Fin k)).comp j1 : W →ₗ⋆[ℂ] MvPolynomial (Fin k × Fin k) ℂ) ξ =
      MvPolynomial.map (starRingEnd ℂ) (r • j0 ξ) := fun _ => rfl
  refine ⟨(conjL (Fin k × Fin k)).comp j1, ?_, ?_, ?_, ?_⟩
  · intro ξ
    rw [hjapp]
    exact hcmem _ (Submodule.smul_mem _ _ (hj0_mem ξ))
  · intro p hp
    have hp' := hcmem p hp
    rw [← hrange] at hp'
    obtain ⟨y, hy⟩ := hp'
    refine ⟨(Real.sqrt c : ℂ) • A.symm y, ?_⟩
    rw [hjapp, map_smul j0, hj0, LinearEquiv.apply_symm_apply, smul_smul, hrR, one_smul, hy]
    exact conjL_conjL p
  · intro η ξ
    rw [hjapp, hjapp, hcnf, normFock_smul_left', normFock_smul_right, ← hB, hcB']
    rw [← mul_assoc, ← mul_assoc, hrr, one_mul]
  · intro g hg ξ
    rw [hjapp, hjapp, hj0_eq g hg]
    simp only [map_starRingEnd_smul, hcrow]
    rw [hrs, map_smul (Formalism.GradedWeylDivisibility.rowAct ℂ gᴴ)]
    obtain ⟨hs, h0⟩ := star_det_of_unitary hg
    have hgm : gᵀ.map (starRingEnd ℂ) = gᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hdet : starRingEnd ℂ (g.det ^ lam.detShift) = g.det ^ (-lam.detShift) := by
      rw [map_zpow₀, starRingEnd_apply, hs, _root_.inv_zpow']
    rw [hgm, hdet, smul_comm]
end GlobalTheory.WeylConjType
