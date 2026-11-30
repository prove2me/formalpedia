-- Prove2me | solution 1 for GlobalTheory.ProdFundDom.setIntegral_eq_zero_of_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:16:59.810728+00:00
-- url     : https://prove2.me/submissions/9ef2dc64-e79f-4f29-b4e6-3bbb23ca25d3

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_fa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularQuotientIntegralFormula
import Theorems.hex_64.hex_13.Thm_GlobalTheory_ProdFundDom_isFundamentalDomain_prod
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open MeasureTheory Set
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ProdFundDom
namespace GlobalTheory.ProdFundDom
theorem _root_.solution : ∀ (G T L : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T] [T2Space T]
    [MeasurableSpace T] [BorelSpace T]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L] [T2Space L]
    [MeasurableSpace L] [BorelSpace L]
    (φ : T × L ≃ₜ* G) (Γ : Subgroup G) (ΓT : Subgroup T) (ΓL : Subgroup L) [DiscreteTopology ΓT],
    (∀ p : T × L, φ p ∈ Γ ↔ p.1 ∈ ΓT ∧ p.2 ∈ ΓL) →
    ∀ (A : G → ℂ) (a : L → ℂ), (∀ p : T × L, A (φ p) = a p.2) →
    (∀ (μ : Measure G) (𝓕 : Set G), μ.IsHaarMeasure → IsFundamentalDomain Γ 𝓕 μ →
      IntegrableOn A 𝓕 μ ∧ ∫ m in 𝓕, A m ∂μ = 0) →
    ∀ (μ₁ : Measure L) (𝓕₁ : Set L), μ₁.IsHaarMeasure → IsFundamentalDomain ΓL 𝓕₁ μ₁ →
      IntegrableOn a 𝓕₁ μ₁ ∧ ∫ m in 𝓕₁, a m ∂μ₁ = 0 := by
  intro G T L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ Γ ΓT ΓL _ hΓ A a hA hint μ₁ 𝓕₁ hμ₁ h₁
  let ν : Measure T := Measure.haar
  let e : (T × L) ≃ᵐ G := φ.toHomeomorph.toMeasurableEquiv
  let μ : Measure G := (ν.prod μ₁).map φ
  have he : MeasurePreserving e (ν.prod μ₁) μ := ⟨e.measurable, rfl⟩
  haveI : μ.IsHaarMeasure := MulEquiv.isHaarMeasure_map (ν.prod μ₁) φ.toMulEquiv φ.continuous φ.symm.continuous
  let D := AutomorphicL2Unitary.stdDom ΓT
  let S := D ×ˢ 𝓕₁
  have hF : IsFundamentalDomain Γ (e.symm ⁻¹' S) μ := by
    refine (isFundamentalDomain_prod ΓT ΓL ν μ₁ h₁).preimage_of_equiv
      (MeasurePreserving.symm e he).quasiMeasurePreserving
      (e := fun γ => ⟨φ γ, (hΓ γ).2 (Subgroup.mem_prod.1 γ.2)⟩) ⟨fun x y h => ?_, fun γ => ?_⟩ fun g x => ?_
    · exact Subtype.ext (φ.injective (congrArg Subtype.val h))
    · refine ⟨⟨φ.symm γ, Subgroup.mem_prod.2 ((hΓ _).1 (by simpa using γ.2))⟩, Subtype.ext (by simp)⟩
    · show φ.symm (φ g * x) = g * φ.symm x
      rw [map_mul, φ.symm_apply_apply]
  obtain ⟨hI0, hZ0⟩ := hint μ _ inferInstance hF
  have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext p; simp
  have hcomp : A ∘ e = fun p : T × L => a p.2 := funext fun p => hA p
  have hI1 : IntegrableOn (fun p : T × L => a p.2) S (ν.prod μ₁) := by
    rw [← hcomp, ← hpre]; exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 hI0
  have hZ1 : ∫ p in S, a p.2 ∂(ν.prod μ₁) = 0 := by
    rw [← hZ0, ← he.setIntegral_preimage_emb e.measurableEmbedding, hpre]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => (hA p).symm)
  rw [IntegrableOn, ← Measure.prod_restrict] at hI1
  rw [← Measure.prod_restrict] at hZ1
  have hD0 : ν D ≠ 0 := (AutomorphicL2Unitary.isFundamentalDomain_stdDom ΓT ν).measure_ne_zero (NeZero.ne _)
  haveI : NeZero (ν.restrict D) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  obtain ⟨_, hσ⟩ := hI1.prod_right_ae.exists
  refine ⟨hσ, ?_⟩
  rw [integral_fun_snd] at hZ1
  by_cases htop : ν D = ⊤
  · have hfin := hI1.2
    rw [HasFiniteIntegral, lintegral_prod _ hI1.1.enorm] at hfin
    simp only [lintegral_const, Measure.restrict_apply_univ, htop] at hfin
    have hK : ∫⁻ y, ‖a y‖ₑ ∂(μ₁.restrict 𝓕₁) = 0 := by
      by_contra hK
      rw [ENNReal.mul_top hK] at hfin
      exact lt_irrefl _ hfin
    have hae : a =ᵐ[μ₁.restrict 𝓕₁] 0 := by
      filter_upwards [(lintegral_eq_zero_iff' hσ.1.enorm).1 hK] with y hy
      simpa using hy
    rw [integral_congr_ae hae]; simp
  · have hr : (ν.restrict D).real univ ≠ 0 := by
      rw [measureReal_def, Measure.restrict_apply_univ]
      exact ENNReal.toReal_ne_zero.2 ⟨hD0, htop⟩
    exact (smul_eq_zero.1 hZ1).resolve_left hr
end GlobalTheory.ProdFundDom
