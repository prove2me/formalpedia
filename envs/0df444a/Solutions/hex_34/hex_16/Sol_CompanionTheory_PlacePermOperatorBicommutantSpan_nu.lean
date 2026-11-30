-- Prove2me | solution 1 for CompanionTheory.PlacePermOperatorBicommutantSpan.nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:11:49.429839+00:00
-- url     : https://prove2.me/submissions/ad91b738-826b-4efb-93ea-7da61c1377bd

import Definitions.hex_e2.hex_42.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_ContinuousPm
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_43.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ModulusCharacterUnitActionProductStatement
import Definitions.hex_f0.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarMeasureIwasawaDecompositionStatement
import Definitions.hex_c8.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarInvariantUnitaryActionStatement
import Definitions.hex_e0.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RationalTuplesDiscreteCocompactAdelicStatement
import Definitions.hex_a3.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdeleRingCocompactDiscreteNumberFieldStatement
import Definitions.hex_10.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainExistsUnitaryStatement
import Definitions.hex_bf.hex_e2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitsDecompositionFlowCompactStatement
import Definitions.hex_b7.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicAndBlockOneNondegenerateStatement
import Definitions.hex_a4.hex_29.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_ActWSmul
import Theorems.hex_58.hex_da.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_actW_smul
import Theorems.hex_a9.hex_c7.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_par
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_24.hex_6f.Thm_GlobalTheory_T_adele_ring_cocompact_discrete_number_field
import Theorems.hex_06.hex_20.Thm_GlobalTheory_T_adeles_locally_compact_second_countable
import Theorems.hex_13.hex_f8.Thm_GlobalTheory_T_adelic_haar_invariant_unitary_action
import Theorems.hex_95.hex_c2.Thm_GlobalTheory_T_adelic_unitary_group_locally_compact
import Theorems.hex_b9.hex_ab.Thm_GlobalTheory_T_adelic_units_decomposition_flow_compact
import Theorems.hex_f3.hex_83.Thm_GlobalTheory_T_haar_fundamental_domain_exists_unitary
import Theorems.hex_33.hex_8e.Thm_GlobalTheory_T_hyperbolic_and_block_one_nondegenerate
import Theorems.hex_aa.hex_9b.Thm_GlobalTheory_T_modulus_character_unit_action_product
import Theorems.hex_fd.hex_fe.Thm_GlobalTheory_T_rational_tuples_discrete_cocompact_adelic
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_92.hex_88.Thm_GlobalTheory_T_triple_product_measure_map_mul_left_invariant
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open CompanionTheory CompanionTheory.PlacePermOperatorBicommutantSpan
set_option maxHeartbeats 1000000
namespace CompanionTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → FinVol F E σ M J → ∀ τ : Multiplicative ℝ →* (AF F ⊗[F] E)ˣ, IsFlow τ → ∃ (P : Subgroup (HA (AF F) σ (hypJ J))) (ν : Measure (HA (AF F) σ (hypJ J))) (S : ℤ → Set (HA (AF F) σ (hypJ J))) (ω : Set (AF F ⊗[F] E)ˣ) (Kc : ℝ≥0∞), (∀ h, h ∈ P ↔ ∃ a : (AF F ⊗[F] E)ˣ, actW (AF F) σ _ h (eOne _ (M + 1)) = (a : AF F ⊗[F] E) • eOne _ (M + 1)) ∧ SFinite ν ∧ (∀ p ∈ P, ν.map (fun g => p * g) = ν) ∧ (∀ U ∈ 𝓝 (1 : HA (AF F) σ (hypJ J)), ν U ≠ 0) ∧ IsCompact ω ∧ Kc < ⊤ ∧ (∀ j, MeasurableSet (S j)) ∧ (∀ j : ℤ, ν (S j) ≤ Kc * ENNReal.ofReal (Real.exp (-(2 * Module.finrank ℚ F * (M + 1) * (j : ℝ))))) ∧ (∀ j : ℤ, ∀ p ∈ S j, p ∈ P ∧ ∃ c ∈ ω, actW (AF F) σ _ p (eOne _ (M + 1)) = ((τ (Multiplicative.ofAdd (j : ℝ)) * c : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) • eOne _ (M + 1)) ∧ ∀ᵐ p ∂ν, ∃ γ ∈ P, HA.mat (AF F) σ (hypJ J) γ ∈ HFin (AF F) σ (hypJ J) ∧ ∃ j, γ * p ∈ S j := by
  intro F E _ _ _ _ _ σ hcm M J hJ hfin τ hτ
  obtain ⟨⟨_, _, _⟩, -⟩ := GlobalTheory.T.adeles_locally_compact_second_countable F
  obtain ⟨_, _, _, _, hsc, -, -, hB, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hcm (AF F)
  have := hB 1 M
  have : BorelSpace (AF F) := ⟨rfl⟩
  obtain ⟨_, _, _, _, _, -⟩ := GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hcm M J hJ (AF F)
  obtain ⟨_, _, _, _, _, hact⟩ := GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hcm _ _ (GlobalTheory.T.hyperbolic_and_block_one_nondegenerate F E σ hcm M J hJ).1 (AF F)
  obtain ⟨-, a1, a2, -⟩ := hact 1
  letI : MeasurableSpace (AF F ⊗[F] E)ˣ := borel _
  have : BorelSpace (AF F ⊗[F] E)ˣ := ⟨rfl⟩
  have : SecondCountableTopology (AF F ⊗[F] E)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (AF F ⊗[F] E)ˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  obtain ⟨nn, ι, mm, c, hΨ, cn, ci, cm, cc, n0, nmul, -, hin, hmn, hmi, hline, hdec, rn, ri, rm⟩ :=
    par F E σ hcm M J hJ
  obtain ⟨⟨μ₁, hμ₁⟩, hex⟩ := GlobalTheory.T.haar_fundamental_domain_exists_unitary F E σ hcm M J hJ
  obtain ⟨-, ⟨𝓕, h𝓕m, h𝓕, hcov⟩, -⟩ := hex μ₁ hμ₁
  have : μ₁.IsHaarMeasure := hμ₁
  set μW : Measure (Fin 1 → Fin M → AF F ⊗[F] E) := Measure.addHaar with hμW
  set μA : Measure (AF F) := Measure.addHaar with hμA
  set μT : Measure (AF F ⊗[F] E)ˣ := Measure.haar with hμT
  obtain ⟨χ, χc, χ1, χ2⟩ := GlobalTheory.T.modulus_character_unit_action_product F E σ hcm τ hτ M μW μA inferInstance inferInstance
  obtain ⟨ω, hω, hid⟩ := GlobalTheory.T.adelic_units_decomposition_flow_compact F E σ hcm τ hτ
  obtain ⟨⟨CW, hCW, hW⟩, -⟩ := GlobalTheory.T.rational_tuples_discrete_cocompact_adelic F E σ hcm 1 M
  obtain ⟨⟨CA, hCA, hA⟩, -⟩ := GlobalTheory.T.adele_ring_cocompact_discrete_number_field F
  obtain ⟨B, hBd⟩ := (hω.image χc).bddAbove
  set m := (μW.prod μA).prod (μ₁.prod (μT.withDensity fun s => (χ s : ℝ≥0∞))) with hm
  have hemb := hΨ.measurableEmbedding
  have hχm : Measurable fun s => (χ s : ℝ≥0∞) := (ENNReal.continuous_coe.comp χc).measurable
  let P : Subgroup (HA (AF F) σ (hypJ J)) :=
    { carrier := {h | ∃ a : (AF F ⊗[F] E)ˣ, actW (AF F) σ _ h (eOne _ (M + 1)) = (a : AF F ⊗[F] E) • eOne _ (M + 1)}
      one_mem' := ⟨1, by rw [a1, Units.val_one, one_smul]⟩
      mul_mem' := by
        rintro g h ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨b * a, by rw [a2, hb, actW_smul, ha, Units.val_mul, mul_smul]⟩
      inv_mem' := by
        rintro g ⟨a, ha⟩
        refine ⟨a⁻¹, ?_⟩
        have := congrArg (fun X => ((a⁻¹ : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) • actW (AF F) σ _ g⁻¹ X) ha
        simp only [← a2, inv_mul_cancel, a1, actW_smul, smul_smul, Units.inv_mul, one_smul] at this
        exact this.symm }
  have hωj : ∀ j : ℤ, IsCompact ((fun x => τ (Multiplicative.ofAdd (j : ℝ)) * x) '' ω) := fun j =>
    hω.image (continuous_const.mul continuous_id)
  refine ⟨P, m.map fun z => nn z.1 * ι z.2.1 * mm z.2.2,
    fun j => (fun z => nn z.1 * ι z.2.1 * mm z.2.2) '' ((CW ×ˢ CA) ×ˢ (𝓕 ×ˢ
      ((fun x => τ (Multiplicative.ofAdd (j : ℝ)) * x) '' ω))), ω, μW CW * μA CA * (μ₁ 𝓕 * (B * μT ω)),
    fun _ => Iff.rfl, inferInstance, ?_, fun U hU h0 => ?_, hω, ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · rintro g ⟨a, ha⟩
    obtain ⟨p, u, rfl⟩ := hdec g a ha
    refine GlobalTheory.T.triple_product_measure_map_mul_left_invariant _ _ _ _ (μW.prod μA) μ₁ μT nn ι mm χ cn.measurable ci.measurable cm.measurable
      χc.measurable (fun p => ⟨fun x => (p.1 + x.1, p.2 + x.2 + c p.1 x.1), ?_, fun x => nmul _ _ _ _⟩)
      (fun u => ⟨Prod.map (actW (AF F) σ J u) id, ?_, fun x => hin u _ _⟩)
      (fun t => ⟨_, ?_, χ1 t, fun x => hmn t _ _⟩) hmi p u a
    · refine (measurePreserving_add_left μW p.1).skew_product (g := fun w y => p.2 + y + c p.1 w) ?_
        (ae_of_all _ fun w => ?_)
      · exact ((continuous_const.add continuous_snd).add (cc.comp (continuous_const.prodMk continuous_fst))).measurable
      · simpa only [add_right_comm p.2] using map_add_left_eq_self μA (p.2 + c p.1 w)
    · obtain ⟨-, -, -, -, -, hact'⟩ := GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hcm M J hJ (AF F)
      exact MeasurePreserving.prod ⟨((hact' 1).1.comp (continuous_const.prodMk continuous_id)).measurable,
        GlobalTheory.T.adelic_haar_invariant_unitary_action F E σ hcm M J hJ μW inferInstance u⟩ (MeasurePreserving.id μA)
    · exact Continuous.measurable (by fun_prop)
  · have : (μT.withDensity fun s => (χ s : ℝ≥0∞)).IsOpenPosMeasure :=
      (withDensity_absolutelyContinuous' hχm.aemeasurable (ae_of_all _ fun s => by
        have : χ s * χ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact_mod_cast left_ne_zero_of_mul_eq_one this)).isOpenPosMeasure
    have h1 := measure_mono_null interior_subset h0
    rw [hemb.map_apply] at h1
    refine (isOpen_interior.preimage hΨ.continuous).measure_ne_zero m ⟨((0, 0), 1, 1), ?_⟩ h1
    show nn (0, 0) * ι 1 * mm 1 ∈ interior U
    rw [n0, map_one, map_one, one_mul, one_mul]
    exact mem_interior_iff_mem_nhds.2 hU
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hCW.measure_lt_top hCA.measure_lt_top)
      (ENNReal.mul_lt_top ((hfin.2 μ₁ hμ₁).2 𝓕 h𝓕) (ENNReal.mul_lt_top ENNReal.coe_lt_top hω.measure_lt_top))
  · exact hemb.measurableSet_image.2
      ((hCW.measurableSet.prod hCA.measurableSet).prod (h𝓕m.prod (hωj j).measurableSet))
  · rw [hemb.map_apply, hemb.injective.preimage_image, hm, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      withDensity_apply _ (hωj j).measurableSet, mul_assoc (μW CW * μA CA), mul_assoc (μ₁ 𝓕), ← χ2,
      ENNReal.ofReal_coe_nnreal]
    gcongr
    calc _ ≤ ∫⁻ _ in (fun x => τ (Multiplicative.ofAdd (j : ℝ)) * x) '' ω,
          ((χ (τ (Multiplicative.ofAdd (j : ℝ))) * B : ℝ≥0) : ℝ≥0∞) ∂μT := by
          refine setLIntegral_mono' (hωj j).measurableSet ?_
          rintro _ ⟨x, hx, rfl⟩
          rw [map_mul]
          exact_mod_cast mul_le_mul_right (hBd ⟨x, hx, rfl⟩) _
      _ = _ := by
          rw [setLIntegral_const, Set.image_mul_left, measure_preimage_mul, ENNReal.coe_mul]; ring
  · rintro j _ ⟨⟨p, u, _⟩, ⟨-, -, x, hx, rfl⟩, rfl⟩
    exact ⟨⟨_, hline p u _⟩, x, hx, hline p u _⟩
  · refine hemb.ae_map_iff.2 (ae_of_all _ fun ⟨⟨w, t⟩, u, a⟩ => ?_)
    obtain ⟨l, a', x, j, hl, hx, rfl⟩ := hid a
    obtain ⟨γ, hγ, hγu⟩ := hcov u
    obtain ⟨w₁, t₁, e1⟩ : ∃ w₁ t₁, mm a'⁻¹ * nn (w, t) = nn (w₁, t₁) * mm a'⁻¹ := ⟨_, _, hmn _ _ _⟩
    obtain ⟨X, hX⟩ := hW (actW (AF F) σ J γ w₁)
    obtain ⟨r, hr⟩ := hA (t₁ + c (ratTup (AF F) (-X)) (actW (AF F) σ J γ w₁))
    refine ⟨nn (ratTup (AF F) (-X), algebraMap F (AF F) (-r)) * ι γ * mm a'⁻¹, ⟨_, hline _ _ _⟩,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (rn _ _) (ri _ hγ)) (rm l⁻¹ _ (Units.inv_eq_of_mul_eq_one_right
        (by rw [hl, ← map_mul, Units.mul_inv, map_one]))), j,
      ((ratTup (AF F) (-X) + actW (AF F) σ J γ w₁, algebraMap F (AF F) (-r) + t₁ +
        c (ratTup (AF F) (-X)) (actW (AF F) σ J γ w₁)), γ * u, τ (Multiplicative.ofAdd (j : ℝ)) * x),
      ⟨⟨?_, ?_⟩, hγu, x, hx, rfl⟩, ?_⟩
    · have e : ratTup (F := F) (AF F) (-X) = -ratTup (AF F) X := funext fun a => funext fun i => map_neg _ _
      rwa [e, neg_add_eq_sub]
    · rwa [map_neg, add_assoc, neg_add_eq_sub]
    · show nn _ * ι (γ * u) * mm _ = _ * (nn (w, t) * ι u * mm _)
      rw [← nmul, map_mul ι, mul_assoc a', map_mul mm a']
      simp only [← mul_assoc]
      rw [mul_assoc _ (mm a'⁻¹) (nn (w, t)), e1, ← mul_assoc, mul_assoc _ (ι γ) (nn (w₁, t₁)), hin, ← mul_assoc,
        mul_assoc _ (mm a'⁻¹) (ι u), hmi, ← mul_assoc, mul_assoc _ (mm a'⁻¹) (mm a'), ← map_mul mm, inv_mul_cancel,
        map_one, mul_one]
end CompanionTheory.PlacePermOperatorBicommutantSpan
