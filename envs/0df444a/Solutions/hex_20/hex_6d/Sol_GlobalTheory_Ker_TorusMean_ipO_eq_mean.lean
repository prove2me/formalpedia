-- Prove2me | solution 1 for GlobalTheory.Ker.TorusMean.ipO_eq_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:43:09.978592+00:00
-- url     : https://prove2.me/submissions/406694f5-e023-4c38-8044-5504259dd07b

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_2a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaInnerProductEqRealTorusMean
import Theorems.hex_49.hex_16.Thm_GlobalTheory_Ker_TorusMean_mem_tube
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_Ker_TorusMean_discrete_image
import Theorems.hex_63.hex_de.Thm_GlobalTheory_Ker_TorusMean_integral_eq_mean
import Theorems.hex_d4.hex_5d.Thm_GlobalTheory_Ker_TorusMean_finW_add
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ker_TorusMean_finW_nsmul
import Theorems.hex_d4.hex_f8.Thm_GlobalTheory_Ker_TorusMean_fin_finW
import Theorems.hex_b7.hex_9e.Thm_GlobalTheory_Ker_TorusMean_real_rat_sub
import Theorems.hex_d4.hex_62.Thm_GlobalTheory_Ker_TorusMean_realPt_ratW
import Theorems.hex_6b.hex_a2.Thm_GlobalTheory_Ker_TorusMean_nsmul_cancel
import Theorems.hex_a7.hex_ae.Thm_GlobalTheory_Ker_TorusMean_eq_zero_of_embR
import Theorems.hex_bf.hex_7e.Thm_GlobalTheory_Ker_TorusMean_embR_smul
import Theorems.hex_54.hex_1c.Thm_GlobalTheory_Ker_TorusMean_mem_latR_iff
import Theorems.hex_e7.hex_cd.Thm_GlobalTheory_Ker_TorusMean_span_stdL
import Theorems.hex_3a.hex_9a.Thm_GlobalTheory_Ker_TorusMean_haar_WR
import Theorems.hex_21.hex_62.Thm_GlobalTheory_Ker_TorusMean_mul_conj_phase
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_e1.hex_d1.Thm_GlobalTheory_SW_TensLat_mem_tens_stdL
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_90.hex_dc.Thm_GlobalTheory_T_completedTensorLattice_strongApprox_open_compact
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_T_realPoints_classicalModel_realVectorSpace
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_T_thetaFunction_space_heisenberg_laws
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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

section
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal

namespace P2MCheckedOrbitSectionProof
section Existence

variable {G X : Type*} [Group G] [MulAction G X]

@[to_additive exists_measurableSet_addOrbitSection_of_discreteOrbits
]
private theorem exists_measurableSet_orbitSection_of_discreteOrbits [Countable G] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableConstSMul G X] (hfix : ∀ g : G, MeasurableSet {x : X | g • x = x})
    (hdisc : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ∈ U → g • x = x) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ x, ∃ g : G, g • x ∈ D) ∧
      ∀ x ∈ D, ∀ g : G, g • x ∈ D → g • x = x := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨B, hB⟩ := (hbc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hBo : ∀ n, IsOpen (B n) := fun n => by
    have : B n ∈ insert ∅ b := hB ▸ mem_range_self n
    rcases this with h | h
    · rw [h]; exact isOpen_empty
    · exact hb.isOpen h
  let S : ℕ → Set X := fun n => B n ∩ ⋂ g : G, (((g • ·) ⁻¹' B n)ᶜ ∪ {x | g • x = x})
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    (hBo n).measurableSet.inter <| MeasurableSet.iInter fun g =>
      ((measurable_const_smul g) (hBo n).measurableSet).compl.union (hfix g)
  have hSmem : ∀ n x, x ∈ S n ↔ x ∈ B n ∧ ∀ g : G, g • x ∈ B n → g • x = x := fun n x => by
    simp only [S, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_preimage,
      mem_setOf_eq, imp_iff_not_or]
  have hS : ∀ x, ∃ n, x ∈ S n := fun x => by
    obtain ⟨U, hU, h⟩ := hdisc x
    obtain ⟨t, ht, hxt, htU⟩ := hb.mem_nhds_iff.1 hU
    have : t ∈ range B := hB ▸ mem_insert_of_mem _ ht
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, (hSmem n x).2 ⟨hxt, fun g hg => h g (htU hg)⟩⟩
  let T : ℕ → Set X := fun n => ⋃ g : G, (g • ·) ⁻¹' S n
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    MeasurableSet.iUnion fun g => (measurable_const_smul g) (hSm n)
  have hTmem : ∀ n x, x ∈ T n ↔ ∃ g : G, g • x ∈ S n := fun n x => by simp [T]
  refine ⟨⋃ n, S n \ ⋃ m, ⋃ (_ : m < n), T m, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun n => (hSm n).diff <|
      MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hTm m
  · intro x
    have hx : ∃ n, x ∈ T n := by
      obtain ⟨n, hn⟩ := hS x
      exact ⟨n, (hTmem n x).2 ⟨1, by simpa using hn⟩⟩
    obtain ⟨g, hg⟩ := (hTmem _ x).1 (Nat.find_spec hx)
    refine ⟨g, mem_iUnion.2 ⟨Nat.find hx, hg, fun h => ?_⟩⟩
    obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 h
    obtain ⟨k, hk⟩ := (hTmem _ _).1 h
    exact Nat.find_min hx hm ((hTmem _ _).2 ⟨k * g, by rwa [mul_smul]⟩)
  · intro x hx g hg
    obtain ⟨n, hn, hn'⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm, hm'⟩ := mem_iUnion.1 hg
    rcases lt_trichotomy m n with h | rfl | h
    · exact (hn' (mem_iUnion₂.2 ⟨m, h, (hTmem _ _).2 ⟨g, hm⟩⟩)).elim
    · exact ((hSmem _ _).1 hn).2 g ((hSmem _ _).1 hm).1
    · exact (hm' (mem_iUnion₂.2 ⟨n, h, (hTmem _ _).2 ⟨g⁻¹, by rwa [inv_smul_smul]⟩⟩)).elim

end Existence
section DiscreteSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ]

@[to_additive countable_of_discrete_addSubgroup
]
private theorem countable_of_discrete_subgroup : Countable Γ :=
  TopologicalSpace.separableSpace_iff_countable.1 inferInstance

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
@[to_additive exists_nhds_zero_inter_addSubgroup]
private theorem exists_nhds_one_inter_subgroup : ∃ V ∈ 𝓝 (1 : G), ∀ g ∈ Γ, g ∈ V → g = 1 := by
  have h : ({1} : Set Γ) ∈ 𝓝 (1 : Γ) := (isOpen_discrete _).mem_nhds rfl
  rw [nhds_induced, mem_comap] at h
  obtain ⟨V, hV, h⟩ := h
  exact ⟨V, hV, fun g hg hgV => congrArg Subtype.val (h (a := ⟨g, hg⟩) hgV)⟩

variable [MeasurableSpace G] [BorelSpace G]

@[to_additive exists_isAddFundamentalDomain_addSubgroup
]
private theorem exists_isFundamentalDomain_subgroup :
    ∃ D : Set G, MeasurableSet D ∧ (∀ x, ∃! g : Γ, g • x ∈ D) ∧
      ∀ μ : Measure G, IsFundamentalDomain Γ D μ := by
  have := countable_of_discrete_subgroup Γ
  have hfree : ∀ (g : Γ) (x : G), g • x = x → g = 1 := fun g x h =>
    Subtype.ext (mul_eq_right.1 h)
  obtain ⟨V, hV, hV1⟩ := exists_nhds_one_inter_subgroup Γ
  obtain ⟨D, hD, hc, hu⟩ := exists_measurableSet_orbitSection_of_discreteOrbits (G := Γ) (X := G)
    (fun g => by
      by_cases hg : g = 1
      · simp [hg]
      · have : {x : G | g • x = x} = ∅ := eq_empty_of_forall_notMem fun x hx => hg (hfree g x hx)
        simp [this])
    (fun x => by
      refine ⟨(· * x⁻¹) ⁻¹' V, (continuous_mul_const _).continuousAt.preimage_mem_nhds
        (by simpa using hV), fun g hg => ?_⟩
      have h1 : (g : G) ∈ V := by
        have : (g : G) * x * x⁻¹ ∈ V := hg
        simpa using this
      have : g = 1 := Subtype.ext (hV1 g g.2 h1)
      rw [this, one_smul])
  have h : ∀ x, ∃! g : Γ, g • x ∈ D := fun x => by
    obtain ⟨g, hg⟩ := hc x
    refine ⟨g, hg, fun k hk => ?_⟩
    have := hu _ hg (k * g⁻¹) (by rwa [mul_smul, inv_smul_smul])
    exact mul_inv_eq_one.1 (hfree _ _ this)
  exact ⟨D, hD, h, fun μ => IsFundamentalDomain.mk' hD.nullMeasurableSet h⟩

end DiscreteSubgroup
#print axioms exists_measurableSet_addOrbitSection_of_discreteOrbits
#print axioms countable_of_discrete_addSubgroup
#print axioms exists_nhds_zero_inter_addSubgroup
#print axioms exists_isAddFundamentalDomain_addSubgroup
#print axioms exists_measurableSet_orbitSection_of_discreteOrbits
#print axioms countable_of_discrete_subgroup
#print axioms exists_nhds_one_inter_subgroup
#print axioms exists_isFundamentalDomain_subgroup
end P2MCheckedOrbitSectionProof
end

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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.TorusMean
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.Ker.TorusMean
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 → ∀ f f', C.IsTh f → C.IsTh f' → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N → (∃ Fd : Set (WR C.X S.rank), IsAddFundamentalDomain (latR C.X S.rank N) Fd volume) ∧ ∀ Fd : Set (WR C.X S.rank), IsAddFundamentalDomain (latR C.X S.rank N) Fd volume → ∀ F : WR C.X S.rank → ℂ, (∀ w, IsRealPt w → f w * conj (f' w) = F (C.realPt w)) → ipO μ 𝓕 f f' = ((volume Fd).toReal : ℂ)⁻¹ * ∫ v in Fd, F v := by
  intro D S T C μ 𝓕 hcov f f' hf hf'
  unfold IsCovolOne at hcov
  obtain ⟨hμ, h𝓕, h1⟩ := hcov
  obtain ⟨R, hRc, hpc, hpadd, hRv, hRreal, hfp, hfin0, -, -⟩ := GlobalTheory.T.realPoints_classicalModel_realVectorSpace D S T C
  have hstdfg : (stdL D.host.E S.rank).FG := by
    unfold stdL
    exact Submodule.fg_span (Set.finite_range _)
  obtain ⟨hA1, hA2, hA3, -, hA5, hA6⟩ := GlobalTheory.T.completedTensorLattice_strongApprox_open_compact D S T C (stdL D.host.E S.rank) C.X.Λ
    ⟨hstdfg, span_stdL⟩ ⟨C.X.Λ_fg, C.X.Λ_span⟩
  obtain ⟨-, -, hTh⟩ := GlobalTheory.T.thetaFunction_space_heisenberg_laws D S T C
  obtain ⟨-, -, -, -, -, Nf, hNf, hfN⟩ := hTh f hf
  obtain ⟨-, -, -, -, -, Nf', hNf', hfN'⟩ := hTh f' hf'
  have hψ : ∀ x, ‖C.ψ x‖ = 1 := C.std.1.2.1
  set A := hatA S T (tens (stdL D.host.E S.rank) C.X.Λ) with hAdef
  refine ⟨Nf * Nf', Nat.mul_pos hNf hNf', fun N hN hdvd => ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hfU : ∀ u ∈ A, C.rho (N • u) f = f := by
    intro u hu
    have e : N • u = Nf • ((Nf' * k) • u) := by rw [smul_smul, hk, mul_assoc]
    rw [e]
    exact hfN _ (A.nsmul_mem hu _)
  have hf'U : ∀ u ∈ A, C.rho (N • u) f' = f' := by
    intro u hu
    have e : N • u = Nf' • ((Nf * k) • u) := by
      rw [smul_smul, hk]
      congr 1
      ring
    rw [e]
    exact hfN' _ (A.nsmul_mem hu _)
  set h : WO S T → ℂ := fun w => f w * conj (f' w) with hhdef
  have hstep : ∀ w₀ w, C.rho w₀ f = f → C.rho w₀ f' = f' → h (w + w₀) = h w := by
    intro w₀ w e e'
    have a1 := congrFun e w
    have a2 := congrFun e' w
    simp only [Ctx.rho, heisO] at a1 a2
    simp only [hhdef]
    conv_rhs => rw [← a1, ← a2]
    rw [mul_conj_phase (hψ _)]
  have hΓ : ∀ γ ∈ ratL T S, ∀ w, h (γ + w) = h w := by
    rintro _ ⟨z, rfl⟩ w
    have q1 := hf.quasi z w
    have q2 := hf'.quasi z w
    simp only [hhdef]
    change f (ratW T S z + w) * conj (f' (ratW T S z + w)) = _
    rw [q1, q2, mul_conj_phase (hψ _)]
  set U : AddSubgroup (WO S T) := A.map (DistribSMul.toAddMonoidHom (WO S T) N) with hUdef
  have hmemU : ∀ x, x ∈ U ↔ ∃ u ∈ A, N • u = x := fun x => AddSubgroup.mem_map
  have hhU : ∀ u ∈ U, ∀ w, h (w + u) = h w := by
    intro x hx w
    obtain ⟨u, hu, rfl⟩ := (hmemU x).mp hx
    exact hstep _ w (hfU u hu) (hf'U u hu)
  set p : WO S T →+ WR C.X S.rank := AddMonoidHom.mk' C.realPt hpadd with hpdef
  have hpapp : ∀ w, p w = C.realPt w := fun w => rfl
  have hfinsmul : ∀ u ∈ A, C.realPt (N • u) = 0 := by
    intro u hu
    rw [← hpapp, map_nsmul, hpapp, hfin0 u (hA3 u hu).1, smul_zero]
  have hRemb : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E,
      R (embR C.X y) = ratW T S yᵀ - finW S T y := by
    intro y
    have e1 := hRreal _ (real_rat_sub y)
    have e2 : C.realPt (ratW T S yᵀ - finW S T y) = embR C.X y := by
      rw [← hpapp, map_sub, hpapp, hpapp, realPt_ratW, hfin0 _ (fin_finW y), sub_zero]
    rwa [e2] at e1
  have hmemT : ∀ w, w ∈ tube p R U ↔ ∃ u ∈ A, N • u = w - R (C.realPt w) :=
    fun w => (mem_tube p R U w).trans (hmemU _)
  have hO : IsOpen (tube p R U : Set (WO S T)) := by
    convert hA5 N hN using 1
    ext w
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    rw [hmemT]
    constructor
    · rintro ⟨u, hu, e⟩
      refine ⟨u, hu, ?_⟩
      rw [show w - N • u = R (C.realPt w) by rw [e]; abel]
      exact (hRv _).1
    · rintro ⟨u, hu, hr⟩
      refine ⟨u, hu, ?_⟩
      have e1 := hRreal _ hr
      have e2 : C.realPt (w - N • u) = C.realPt w := by
        rw [← hpapp, map_sub, hpapp, hpapp, hfinsmul u hu, sub_zero]
      rw [e2] at e1
      rw [e1]
      abel
  have hcov' : ∀ w, ∃ γ ∈ ratL T S, γ + w ∈ tube p R U := by
    intro w
    obtain ⟨y, hy⟩ := hA1 _ (hfp w)
    obtain ⟨-, hsplit⟩ := hA3 _ hy
    obtain ⟨y', -, u', hu', e⟩ := hsplit N hN
    refine ⟨-(ratW T S (y + y')ᵀ), (ratL T S).neg_mem ⟨(y + y')ᵀ, rfl⟩, ?_⟩
    rw [hmemT]
    refine ⟨u', hu', ?_⟩
    have e3 : C.realPt (-(ratW T S (y + y')ᵀ) + w) = -embR C.X (y + y') + C.realPt w := by
      rw [← hpapp, map_add, map_neg, hpapp, hpapp, realPt_ratW]
    rw [e3, map_add, map_neg, hRemb, finW_add]
    rw [show N • u' = w - R (C.realPt w) - finW S T y - finW S T y' by rw [e]; abel]
    abel
  have hinj : ∀ γ ∈ ratL T S, γ ∈ U → γ = 0 := by
    rintro _ ⟨z, rfl⟩ hzU
    obtain ⟨u, hu, e⟩ := (hmemU _).mp hzU
    change ratW T S z = 0
    have e' : N • u = ratW T S z := e
    have e1 : embR C.X zᵀ = 0 := by
      rw [← realPt_ratW C zᵀ, Matrix.transpose_transpose, ← e', hfinsmul u hu]
    have e2 := eq_zero_of_embR C.X e1
    rw [← Matrix.transpose_transpose z, e2]
    ext i j
    simp [ratW]
  have hL : ∀ v, v ∈ latR C.X S.rank N ↔ ∃ γ ∈ ratL T S, γ ∈ tube p R U ∧ p γ = v := by
    intro v
    rw [mem_latR_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨ratW T S (N • y)ᵀ, ⟨_, rfl⟩, ?_, ?_⟩
      · rw [hmemT]
        refine ⟨finW S T y, (hA2 y).mpr ((GlobalTheory.SW.TensLat.mem_tens_stdL C.X.Λ y).mpr hy), ?_⟩
        rw [realPt_ratW, hRemb, finW_nsmul]
        abel
      · show C.realPt _ = _
        rw [realPt_ratW, embR_smul]
    · rintro ⟨_, ⟨z, rfl⟩, hzt, rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y, z = yᵀ := ⟨zᵀ, (Matrix.transpose_transpose z).symm⟩
      change ratW T S yᵀ ∈ tube p R U at hzt
      rw [hmemT, realPt_ratW, hRemb] at hzt
      obtain ⟨u, hu, e⟩ := hzt
      have e2 : finW S T y = N • u := by
        rw [e]
        abel
      have hNE : (N : D.host.E) ≠ 0 := by exact_mod_cast hN.ne'
      have hy3 : N • ((N : D.host.E)⁻¹ • y) = y := by
        rw [← Nat.cast_smul_eq_nsmul D.host.E, smul_smul, mul_inv_cancel₀ hNE, one_smul]
      have e3 : finW S T ((N : D.host.E)⁻¹ • y) = u := by
        apply nsmul_cancel hN
        rw [← finW_nsmul, hy3, e2]
      have hmem := (GlobalTheory.SW.TensLat.mem_tens_stdL C.X.Λ _).mp ((hA2 _).mp (by rw [e3]; exact hu))
      refine ⟨(N : D.host.E)⁻¹ • y, hmem, ?_⟩
      show C.realPt (ratW T S yᵀ) = N • embR C.X ((N : D.host.E)⁻¹ • y)
      rw [realPt_ratW, ← embR_smul, hy3]
  have hUc : IsCompact (U : Set (WO S T)) := by
    rw [hUdef, AddSubgroup.coe_map]
    exact hA6.image (show Continuous (DistribSMul.toAddMonoidHom (WO S T) N) from continuous_nsmul N)
  obtain ⟨hTG, hLC, hSC, hT2, hdisc, -⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have := hT2
  have := hdisc
  have := hSC
  have : BorelSpace (WO S T) := ⟨rfl⟩
  have : Countable (ratL T S) := _root_.P2MCheckedOrbitSectionProof.countable_of_discrete_addSubgroup (ratL T S)
  have := haar_WR C.X (n := S.rank)
  have := hμ
  have hLdisc : DiscreteTopology (latR C.X S.rank N) :=
    discrete_image (p := p) hRc hUc (ratL T S) (latR C.X S.rank N) (fun v hv => (hL v).mp hv)
  obtain ⟨Fd0, -, -, hFd0⟩ := _root_.P2MCheckedOrbitSectionProof.exists_isAddFundamentalDomain_addSubgroup (latR C.X S.rank N)
  refine ⟨⟨Fd0, hFd0 volume⟩, fun Fd hFd F hF => ?_⟩
  have hcont : Continuous h := hf.cont.mul (Complex.continuous_conj.comp hf'.cont)
  have key := integral_eq_mean (p := p) (R := R) (U := U) hpc hRc (fun v => (hRv v).2) hUc hO μ volume
    (ratL T S) (latR C.X S.rank N) hL hcov' hinj h𝓕 h1 hFd hcont hΓ hhU
  have hFR : (fun v => h (R v)) = F := by
    funext v
    have := hF (R v) (hRv v).1
    rw [(hRv v).2] at this
    exact this
  show ∫ w in 𝓕, h w ∂μ = _
  rw [key, hFR]
end GlobalTheory.Ker.TorusMean
