-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Slab.ooLintSum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:59:34.481234+00:00
-- url     : https://prove2.me/submissions/7866dfb8-c554-4004-a3ef-4e38a3f7c2d3

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_3d.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldUnfold
import Definitions.hex_3b.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldDCUnfold
import Definitions.hex_fa.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ComplexDoubleCosets_ComplexDoubleCoset
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Theorems.hex_5a.hex_4e.Thm_Formalism_L2_SG_Pf_Slab_countable_of_le
import Theorems.hex_8b.hex_7d.Thm_Formalism_L2_SG_Pf_Slab_countable_of_sub
import Theorems.hex_03.hex_bd.Thm_Formalism_L2_SG_Pf_Slab_dcSingleE
import Theorems.hex_5f.hex_5e.Thm_Formalism_L2_SG_Pf_Slab_exists_doubleTransversal
import Theorems.hex_54.hex_8a.Thm_Formalism_L2_SG_Pf_Slab_exists_NOcol_fund
import Theorems.hex_6e.hex_ac.Thm_Formalism_L2_SG_Pf_Slab_fd_tilingE
import Theorems.hex_1e.hex_1e.Thm_Formalism_L2_SG_Pf_Slab_setLIntegral_slab
import Theorems.hex_11.hex_b1.Thm_Formalism_L2_SG_Pf_Slab_enorm_ph_right
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_0d.hex_63.Thm_Formalism_L2_SG_Pf_countable_of_discrete
import Theorems.hex_89.hex_2b.Thm_Formalism_L2_SG_Pf_exists_fund_srat_holds
import Theorems.hex_f7.hex_ae.Thm_Formalism_L2_SG_Pf_exists_isFund
import Theorems.hex_4d.hex_bb.Thm_Formalism_L2_SG_Pf_exists_rightTransversal
import Theorems.hex_73.hex_b3.Thm_Formalism_L2_SG_Pf_phWellDef_holds
import Theorems.hex_de.hex_58.Thm_Formalism_L2_SG_PoincareInHH_Cut_foldReadyX_holds
import Theorems.hex_d9.hex_38.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_measurable
import Theorems.hex_af.hex_e4.Thm_Formalism_L2_SG_PoincareSeriesSquareIntegrable_mem_stab
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_15.hex_3c.Thm_PI_FoldDCUnfold_W_translation_independent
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
import Theorems.hex_73.hex_1a.Thm_fold_l2_bound_c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.Pf.Slab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
namespace Slab
theorem _root_.solution {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
    (hOK : Formalism.L2.SG.WuDecay.FoldOK X u Y.hK) (hOK' : Formalism.L2.SG.WuDecay.FoldOK X u' Y.hK)
    (hNeat : NeatKu X u Y.hK) (hSC : SlabCoverC) (hTL : TermsLEC) :
    OOLintSum X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') := by
  have : SigmaFinite (Formalism.L2.SG.ProjRows.muInf X.B.I) := inferInstance
  have hKL : X.LevelSubgroupNormalized := Formalism.L2.SG.Closed.level_subgroup_properties X
  have hR : FoldReadyX X := foldReadyX_holds X
  have : SecondCountableTopology X.B.I.GA := hR.2.1
  have : BorelSpace X.B.I.GA := hR.2.2.2.1
  have hdisc : DiscreteTopology (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) := hR.2.2.2.2
  have : Countable (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) := Formalism.L2.SG.Pf.countable_of_discrete _
  have : Countable (Srat X u) := countable_of_le _ (Srat X u) inf_le_left
  have hHaar := @muA_isHaar' X.B.I X.B.μf X.B.sf X.B.haar
  have : SigmaFinite X.B.μf := X.B.sf
  have : X.B.μf.IsHaarMeasure := X.B.haar
  have : SigmaFinite (X.B.I.muA X.B.μf) := by unfold Formalism.MainNotions.S.AutInst.muA; infer_instance
  have hKm := level_subgroup_measurable X Y.hK hKL
  have hWD : PhWellDef X u Y.hK := phWellDef_holds X u
  have hWD' : PhWellDef X u' Y.hK := phWellDef_holds X u'
  obtain ⟨R, hRt⟩ := exists_doubleTransversal (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u')
    inf_le_left inf_le_left
  have hsd : ∀ r : X.B.I.GA, DiscreteTopology (stab (Srat X u) (Srat X u') r) := fun r =>
    DiscreteTopology.of_subset hdisc (fun y hy => (inf_le_left : Srat X u ≤ _) ((mem_stab _ _ _ _).1 hy).1)
  have hFex : ∀ r : X.B.I.GA, ∃ F : Set X.B.I.GA,
      IsFundamentalDomain (stab (Srat X u) (Srat X u') r) F (X.B.I.muA X.B.μf) := fun r => by
    have := hsd r
    obtain ⟨F, -, hF⟩ := exists_isFund (stab (Srat X u) (Srat X u') r)
    exact ⟨F, hF _⟩
  choose Fs hFs using hFex
  obtain ⟨FS, -, hFS⟩ := exists_fund_srat_holds X u
  obtain ⟨FΓ, -, hFΓ⟩ := exists_isFund (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I)
  obtain ⟨Dt0, hDt0⟩ := Formalism.L2.SG.Pf.exists_rightTransversal (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) inf_le_left
  choose Ωs hΩs using exists_NOcol_fund Y u
  obtain ⟨hcov, huniq⟩ := hSC D X Y u Ωs hKL hNeat hΩs
  obtain ⟨n, n', T, T', C, hC, hle⟩ := hTL D X Y u u' Ωs hΩs hOK hOK'
  obtain ⟨⟨F, hF⟩, Ω₀, a0, hc0, h10, hT⟩ := hOK
  obtain ⟨⟨F', hF'⟩, Ω₀', a0', hc0', h10', hT'⟩ := hOK'
  have hΩc : IsCompact (Ω₀ ∪ Ω₀') := hc0.union hc0'
  have hc := @fold_l2_bound_c X.B.I.GA _ _ _ hR.1 hR.2.1 hR.2.2.1 _ hR.2.2.2.1 (X.B.I.muA X.B.μf) hHaar
  have hDc : Countable (Y.Dt u') := countable_of_sub _ (Y.Dt u') (Y.reps u').1
  have hsm : ∀ ρ, MeasurableSet (slab (Y.cs u) ρ (Ωs ρ)) := fun ρ =>
    (hΩs ρ).1.prod ((MeasurableEquiv.mulLeft (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)).measurableSet_image.2 hKm)
  have hdisj : Pairwise (Function.onFun Disjoint fun ρ => slab (Y.cs u) ρ (Ωs ρ)) := by
    intro ρ ρ' hne
    refine Set.disjoint_left.2 fun y h1 h2 => hne ?_
    exact (huniq ρ ρ' y 1 (Subgroup.one_mem _) h1 (by simpa using h2)).2
  have hPm : MeasurableSet (⋃ ρ, slab (Y.cs u) ρ (Ωs ρ)) := MeasurableSet.iUnion hsm

  have hfin : ∀ i j, ∑ ρ, ∫⁻ y in Ωs ρ, ‖Ph X u Y.hK (T i) (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)‖ₑ *
      ∑' δ : Y.Dt u', ‖Ph X u' Y.hK (T' j) ((δ : X.B.I.GA) * (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u))‖ₑ
        ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤ := by
    intro i j
    set G : X.B.I.GA → ℝ≥0∞ := fun z =>
      ‖Ph X u Y.hK (T i) z‖ₑ * ∑' δ : Y.Dt u', ‖Ph X u' Y.hK (T' j) ((δ : X.B.I.GA) * z)‖ₑ with hG
    have hFD := (hT (T i)).1 _ hΩc Set.subset_union_left
    have hFD' := (hT' (T' j)).1 _ hΩc Set.subset_union_right
    have hU := hc (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u') hdisc inf_le_left inf_le_left
      (Ω₀ ∪ Ω₀') hΩc (Or.inl h10) a0 a0' (Ph X u Y.hK (T i)) (Ph X u' Y.hK (T' j)) hFD hFD' F F' hF hF'
      ((hT (T i)).2 _ hΩc F hF) ((hT' (T' j)).2 _ hΩc F' hF') Dt0 (Y.Dt u') hDt0 (Y.reps u') R hRt Fs
      (fun r _ => hFs r) FΓ (hFΓ _)
    have hPhm : Measurable (Ph X u Y.hK (T i)) := hFD.1
    have hPhm' : Measurable (Ph X u' Y.hK (T' j)) := hFD'.1
    have hinv : ∀ s ∈ Srat X u, ∀ y, Ph X u Y.hK (T i) (s * y) = Ph X u Y.hK (T i) y := hFD.2.1
    have hinv' : ∀ s ∈ Srat X u', ∀ y, Ph X u' Y.hK (T' j) (s * y) = Ph X u' Y.hK (T' j) y := hFD'.2.1
    have hGm : Measurable G :=
      hPhm.enorm.mul (Measurable.ennreal_tsum fun δ => (hPhm'.comp (measurable_const_mul _)).enorm)
    have hGi : ∀ s ∈ Srat X u, ∀ y, G (s * y) = G y := by
      intro s hs y
      simp only [hG]
      rw [hinv s hs y]
      congr 1
      have e := PI.FoldDCUnfold.W.translation_independent X.B.I.GA (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u')
        (Y.Dt u') (Y.Dt u') (Y.reps u') (Y.reps u') s ((inf_le_left : Srat X u ≤ _) hs)
        (fun w => ‖Ph X u' Y.hK (T' j) (w * y)‖ₑ) (fun s' hs' w => by
          show ‖Ph X u' Y.hK (T' j) (s' * w * y)‖ₑ = ‖Ph X u' Y.hK (T' j) (w * y)‖ₑ
          rw [mul_assoc, hinv' s' hs'])
      refine Eq.trans (tsum_congr fun δ => ?_) e
      show ‖Ph X u' Y.hK (T' j) ((δ : X.B.I.GA) * (s * y))‖ₑ = ‖Ph X u' Y.hK (T' j) ((δ : X.B.I.GA) * s * y)‖ₑ
      rw [mul_assoc]
    have hGs : ∀ y, G y ≠ 0 → ∃ s ∈ Srat X u, s * y ∈ ⋃ ρ, slab (Y.cs u) ρ (Ωs ρ) := by
      intro y hy
      have hy1 : Ph X u Y.hK (T i) y ≠ 0 := by
        intro h0; apply hy; simp only [hG, h0, enorm_zero, zero_mul]
      have hd : ∃ n h k, IsDec X u y.2 n h k := by
        by_contra hn; apply hy1; unfold Ph; rw [dif_neg hn]
      obtain ⟨s, hs, ρ, hsy⟩ := hcov y hd
      exact ⟨s, hs, Set.mem_iUnion.2 ⟨ρ, hsy⟩⟩
    have hGu : ∀ y ∈ ⋃ ρ, slab (Y.cs u) ρ (Ωs ρ), ∀ s ∈ Srat X u, s * y ∈ ⋃ ρ, slab (Y.cs u) ρ (Ωs ρ) → s = 1 := by
      intro y hy s hs hsy
      obtain ⟨ρ, hρ⟩ := Set.mem_iUnion.1 hy
      obtain ⟨ρ', hρ'⟩ := Set.mem_iUnion.1 hsy
      exact (huniq ρ ρ' y s hs hρ hρ').1
    have hGK : ∀ ρ, ∀ y : X.B.I.Ginf, ∀ k ∈ X.K2,
        G (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u * k) = G (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u) := by
      intro ρ y k hk
      have hyk : ((y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u * k) : X.B.I.GA) =
          (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u) * (1, k) := by simp
      simp only [hG]
      rw [hyk, enorm_ph_right Y.hK hWD (T i) _ k hk]
      congr 1
      refine tsum_congr fun δ => ?_
      rw [← mul_assoc, enorm_ph_right Y.hK hWD' (T' j) _ k hk]
    have e1 := fd_tilingE (X.B.I.muA X.B.μf) (Srat X u) FS (hFS _) _ hPm G hGm hGi hGs hGu
    have e2 : ∫⁻ z in ⋃ ρ, slab (Y.cs u) ρ (Ωs ρ), G z ∂(X.B.I.muA X.B.μf) =
        ∑ ρ, ∫⁻ z in slab (Y.cs u) ρ (Ωs ρ), G z ∂(X.B.I.muA X.B.μf) := by
      rw [lintegral_iUnion hsm hdisj, tsum_fintype]
    have e3 : ∀ ρ, ∫⁻ z in slab (Y.cs u) ρ (Ωs ρ), G z ∂(X.B.I.muA X.B.μf) =
        X.B.μf X.K2 * ∫⁻ y in Ωs ρ, G (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) :=
      fun ρ => setLIntegral_slab X.B.I X.B.μf X.K2 hKm (Ωs ρ) _ G hGm (hGK ρ)
    have e4 := dcSingleE (X.B.I.muA X.B.μf) (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u')
      inf_le_left inf_le_left (Y.Dt u') (Y.reps u') R hRt Fs (fun r _ => hFs r) FS (hFS _)
      (fun z => ‖Ph X u Y.hK (T i) z‖ₑ) (fun z => ‖Ph X u' Y.hK (T' j) z‖ₑ) hPhm.enorm hPhm'.enorm
      (fun s hs y => by simp only [hinv s hs y]) (fun s hs y => by simp only [hinv' s hs y])
    have hK0 : X.B.μf X.K2 ≠ 0 := hKL.2.2.1.ne'
    have hsum : X.B.μf X.K2 * ∑ ρ, ∫⁻ y in Ωs ρ, G (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)
        ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤ := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun ρ _ => e3 ρ), ← e2, ← e1]
      exact lt_of_eq_of_lt e4 hU.2.1
    rcases ENNReal.mul_lt_top_iff.1 hsum with h | h | h
    · exact h.2
    · exact (hK0 h).elim
    · rw [h]; exact ENNReal.zero_lt_top

  unfold OOLintSum
  set J : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') → ℝ≥0∞ := fun t =>
    ∫⁻ x in FundOf t, ‖X.Wu u x‖ₑ * ‖X.Wu u' (t.pt.1⁻¹ * x)‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) with hJ
  set H : Fin n → Fin n' → (Y.cs u).Cl → ℝ≥0∞ := fun i j ρ =>
    ∫⁻ y in Ωs ρ, ‖Ph X u Y.hK (T i) (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)‖ₑ *
      ∑' δ : Y.Dt u', ‖Ph X u' Y.hK (T' j) ((δ : X.B.I.GA) * (y, ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u))‖ₑ
        ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) with hH
  have h1 : ∑' t, J t = ∑ Λ ∈ Y.what₂ u, ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') //
      t.lam = Λ}, J t.1 := by
    have e : ∀ t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'),
        J t = ∑ Λ ∈ Y.what₂ u, if t.lam = Λ then J t else 0 := by
      intro t
      rw [Finset.sum_eq_single_of_mem t.lam t.mem (fun b _ hb => if_neg (fun h => hb h.symm)), if_pos rfl]
    rw [tsum_congr e, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine Finset.sum_congr rfl fun Λ _ => ?_
    have hs := tsum_subtype {t | t.lam = Λ} J
    refine Eq.trans ?_ hs.symm
    exact tsum_congr fun b => by simp only [Set.indicator_apply, Set.mem_setOf_eq]
  have hinj : Set.InjOn (Y.cs u).base (Y.what₂ u : Set (Submodule (𝓞 D.host.E) (VS D).V)) := by
    intro Λ hΛ Λ' hΛ' h
    rw [← (Y.cs u).base_lam Λ hΛ, ← (Y.cs u).base_lam Λ' hΛ', h]
  have h3 : ∀ i j, ∑ Λ ∈ Y.what₂ u, H i j ((Y.cs u).base Λ) ≤ ∑ ρ, H i j ρ := by
    intro i j
    rw [← Finset.sum_image (f := H i j) (fun Λ hΛ Λ' hΛ' h => hinj hΛ hΛ' h)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [h1]
  calc ∑ Λ ∈ Y.what₂ u, ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ}, J t.1
      ≤ ∑ Λ ∈ Y.what₂ u, C * ∑ i, ∑ j, H i j ((Y.cs u).base Λ) := Finset.sum_le_sum fun Λ hΛ => hle Λ hΛ
    _ = C * ∑ i, ∑ j, ∑ Λ ∈ Y.what₂ u, H i j ((Y.cs u).base Λ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ C * ∑ i, ∑ j, ∑ ρ, H i j ρ := by
      gcongr with i _ j _
      exact h3 i j
    _ < ⊤ := by
      refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC) ?_
      refine lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => ?_)
      exact (hfin i j).ne
end Slab
end Formalism.L2.SG.Pf
