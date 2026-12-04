-- Prove2me | solution 1 for CompanionTheory.FamilyDerivativeExpansion.M1.be_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:32:57.669956+00:00
-- url     : https://prove2.me/submissions/1bff29b6-293e-442b-bada-8a3acf8c82e2

import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Definitions.hex_04.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_ThmMOfXi
import Definitions.hex_ff.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_FrameBlockWMem
import Definitions.hex_e3.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDiagExists
import Definitions.hex_7e.hex_33.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsHaarOnIffGroupsUnitaryUnipotentImports
import Definitions.hex_ad.hex_69.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselSubgroupParameterMeasurePreservingImports
import Definitions.hex_68.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselCharacterUnipotentRadicalPropertiesImports
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_63.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_DiscreteSeriesUnitarySmoothBasicImports
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_4a.hex_1d.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_RankOne
import Theorems.hex_c9.hex_2b.Thm_CompanionTheory_FamilyDerivativeExpansion_M1_haar_smul
import Theorems.hex_15.hex_5e.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_Adapted_dec
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_3f.hex_9e.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_decayM
import Theorems.hex_6b.hex_9b.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_thr_le
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_f6.hex_fc.Thm_Formalism_FourierDecayAlt_P_B2x3_haarG
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_cc.hex_c0.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_haar_smul
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_2b.hex_e0.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_haar_smul
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_BesselPsi_uw_inv
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_f7.hex_72.Thm_GlobalTheory_T_besselCharacter_unipotentRadical_properties
import Theorems.hex_e7.hex_c5.Thm_GlobalTheory_T_besselSubgroup_parameter_measurePreserving
import Theorems.hex_f2.hex_dc.Thm_GlobalTheory_T_discreteSeries_unitary_smooth_basic
import Theorems.hex_c0.hex_a1.Thm_GlobalTheory_T_isHaarOn_iff_groups_unitary_unipotent
import Theorems.hex_9c.hex_59.Thm_GlobalTheory_UnipotentRadicalHaar_unimodular_normal
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_f8.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_uw_inv
import Theorems.hex_83.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_uw_inv
import Theorems.hex_94.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopTA_irr_of_DSHpk
import Theorems.hex_04.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopTA_pi_facts
import Theorems.hex_82.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopTA_sqInt_of_DSHpk
import Theorems.hex_27.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_multiplicity_one_hypotheses_hold
import Theorems.hex_8d.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stBeConv
import Theorems.hex_ab.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stDiagExists
import Theorems.hex_79.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_thmM
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.FamilyDerivativeExpansion CompanionTheory.FamilyDerivativeExpansion.M1
namespace CompanionTheory.FamilyDerivativeExpansion.M1
theorem _root_.solution {k r : ℕ} (hk : 1 ≤ k) {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {h : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Mx k r → (H →L[ℂ] H)}
    {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
    {z : Fin (2 * r + k + 1) → ℂ} {u : Fin k → ℝ} {π : Mx k r → (Wp →L[ℂ] Wp)} {μW μN : Measure (Mt k r)}
    (hl : IsHCParam lam) (hσ : PI.UpqRep.IsDSHpk k r ε lam σ) (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam h)
    (hh : 120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ h) (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hπ : PI.UpqRep.IsHCTypeW k r z u π) (hW : PI.BesselPeriodGGP.IsHaarOn (UWset k r z) μW)
    (hN : PI.BesselPeriodGGP.IsHaarOn (Nset k r) μN) :
    ∃ L : H → Wp, ∀ w ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ, ∀ v ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ,
      Integrable (ThreeDimData.beInt z cStd π σ w v) (μW.prod μN) ∧
      be z cStd π σ μW μN w v = (innerSL ℂ (L v)).smulRight (L w) := by
  obtain ⟨hrep, hiso, hcont, hirr⟩ := TopTA.pi_facts (u := u) (π := π) hz hT hπ
  obtain ⟨D0, hDz, hDπ, hD0⟩ := stDiagExists multiplicity_one_hypotheses_hold k r Wp z π hk hz hT hrep hiso hcont hirr
  subst hDz hDπ
  have hfin : IsFiniteMeasure μW := (GlobalTheory.UnipotentRadicalHaar.unimodular_normal k r _ μW μN hz hT hW hN).2.1
  have hm0 : μW Set.univ ≠ 0 := fun e => hW.2.1 (Measure.measure_univ_eq_zero.1 e)
  have hm1 : μW Set.univ ≠ ⊤ := measure_ne_top _ _
  have hWB : B.IsHaarOn (UWset k r D0.z) ((μW Set.univ)⁻¹ • μW) :=
    haar_smul (((GlobalTheory.T.isHaarOn_iff_groups_unitary_unipotent k r μW).2.2 _ hz hT hk).1 hW) (ENNReal.inv_ne_zero.2 hm1) (ENNReal.inv_ne_top.2 hm0)
  let D : B.RealPlaceData k r Wp Wp :=
    { D0 with
      μW := (μW Set.univ)⁻¹ • μW, μW' := (μW Set.univ)⁻¹ • μW, μN := μN, haarW := hWB
      haarW' := by rw [hD0.z_eq]; exact hWB
      haarN := (GlobalTheory.T.isHaarOn_iff_groups_unitary_unipotent k r μN).2.1.1 hN }
  have hD : IsDiag D := ⟨hD0.z_eq, hD0.π_eq, rfl, by
    show ((μW Set.univ)⁻¹ • μW) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hm1], hD0.irr⟩
  obtain ⟨hU, hsq⟩ := TopTA.sqInt_of_DSHpk (σ := σ) hσ D.haarG
  have hm : thrStar ε + ((4 * (2 * r + k + 1) ^ 3 : ℕ) : ℝ) < h := by
    have := DecS.thr_le (n := 2 * r + k + 1) (by omega) ε
    have h1 : (0 : ℝ) < ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 := by positivity
    rw [Nat.cast_mul, Nat.cast_pow]
    push_cast at *
    linarith
  have dec : ∀ w ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ, ∀ v ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ,
      ∃ C : ℝ, ∀ x ∈ B.GV k r, ‖⟪v, σ x w⟫_ℂ‖ ≤ C * B.gN x ^ (-aM k r) := by
    intro w hw v hv
    obtain ⟨C, Ws, -, h2⟩ := DecS.decayM hl hσ hg _ hm v hv
    exact ⟨_, fun x hx => h2 (aM k r) (by unfold aM nR; push_cast; rfl) w hw x hx⟩
  obtain ⟨-, -, -, -, hsm, -, hKT, ⟨w0, hw0, hw0K, -⟩, -⟩ :=
    GlobalTheory.T.discreteSeries_unitary_smooth_basic CompanionTheory.D.gk.admitted.k_finite_smooth k r ε lam ⟨H, σ⟩ ⟨hl, hσ⟩
  have hw0s := hsm w0 (hKT w0 hw0K)
  obtain ⟨C0, hC0⟩ := dec w0 hw0s w0 hw0s
  let X : SigData k r := ⟨H, σ, hU, TopTA.irr_of_DSHpk (σ := σ) hσ, w0, hw0, aM k r, C0, hC0⟩
  have hS : SqIntG D X := hsq
  obtain ⟨l, -, hl2⟩ := thmM k r Wp D X hD hS le_rfl
  have hmp := GlobalTheory.T.besselSubgroup_parameter_measurePreserving k r D.z D.μW μN hk hz hT (((GlobalTheory.T.isHaarOn_iff_groups_unitary_unipotent k r D.μW).2.2 _ hz hT hk).2 hWB) hN
  obtain ⟨-, -, hT4, -, -, hae⟩ := hmp
  have hψ := GlobalTheory.T.besselCharacter_unipotentRadical_properties k r D.z cStd hz
  have e : μW.prod μN = μW Set.univ • D.μW.prod μN := by
    haveI := hN.1
    show _ = μW Set.univ • ((μW Set.univ)⁻¹ • μW).prod μN
    rw [Measure.prod_smul_left, smul_smul, ENNReal.mul_inv_cancel hm0 hm1, one_smul]
  refine ⟨fun w => ((√(μW Set.univ).toReal : ℝ) : ℂ) • l w, fun w hw v hv => ?_⟩
  have hb : Mult1.AS k r + 1 ≤ aM k r := by
    unfold Mult1.AS aM
    have : (1 : ℝ) ≤ nR k r := by unfold nR; exact_mod_cast (by omega : 1 ≤ 2 * r + k + 1)
    have := one_le_pow₀ (n := 3) this
    linarith
  have hI := stBeConv multiplicity_one_hypotheses_hold k r Wp D X hD hS (aM k r) hb w v (dec w hw v hv)
  have hae2 : ThreeDimData.beInt D.z cStd D.π σ w v =ᵐ[D.μW.prod μN] fun p => Mult1.beInt D X w v
      (((fun i j => (Matrix.of p.1 : Mx k r) i j),
        (fun i j => (Matrix.of p.1 * Matrix.of p.2 * (Matrix.of p.1)⁻¹ : Mx k r) i j)) : Mt k r × Mt k r) := by
    filter_upwards [hae] with p hp
    have hi := (Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.uw_inv hp.1).2.2
    have e1 : (Matrix.of p.1 * Matrix.of p.2 * (Matrix.of p.1)⁻¹ : Mx k r) * Matrix.of p.1 =
        Matrix.of p.1 * Matrix.of p.2 := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    have e2 := (hψ.2.2.2.1 _ hp.1 _ hp.2).2.2.1
    show _ = (⟪v, σ ((Matrix.of p.1 * Matrix.of p.2 * (Matrix.of p.1)⁻¹ : Mx k r) * Matrix.of p.1) w⟫_ℂ *
      star (psi k r D.z cStd (Matrix.of p.1 * Matrix.of p.2 * (Matrix.of p.1)⁻¹))) • D.π (Matrix.of p.1)⁻¹
    rw [e1, e2]
    rfl
  have hI2 : Integrable (ThreeDimData.beInt D.z cStd D.π σ w v) (D.μW.prod μN) :=
    (integrable_congr hae2).2 (hT4.integrable_comp_of_integrable hI)
  have hv1 : ∫ p, ThreeDimData.beInt D.z cStd D.π σ w v p ∂(D.μW.prod μN) = rk1 (l w) (l v) := by
    rw [integral_congr_ae hae2, ← hl2 w (dec w hw w0 hw0s) v (dec v hv w0 hw0s)]
    have := integral_map (μ := D.μW.prod μN) hT4.measurable.aemeasurable
      (f := Mult1.beInt D X w v) (by rw [hT4.map_eq]; exact hI.aestronglyMeasurable)
    rw [hT4.map_eq] at this
    exact this.symm
  refine ⟨by rw [e]; exact hI2.smul_measure hm1, ?_⟩
  unfold be
  rw [e, integral_smul_measure]
  show (μW Set.univ).toReal • ∫ p, ThreeDimData.beInt D.z cStd D.π σ w v p ∂(D.μW.prod μN) = _
  rw [hv1]
  ext ξ
  have hs : ((√(μW Set.univ).toReal : ℝ) : ℂ) * ((√(μW Set.univ).toReal : ℝ) : ℂ) = ((μW Set.univ).toReal : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  simp only [rk1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_left, Complex.conj_ofReal, smul_smul]
  rw [← Complex.coe_smul, smul_smul, ← hs]
  congr 1
  ring
end CompanionTheory.FamilyDerivativeExpansion.M1
