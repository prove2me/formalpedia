-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.realIdealBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:45:34.106062+00:00
-- url     : https://prove2.me/submissions/4090e43c-0bde-4125-9f50-35ed7531f0d5

import Mathlib
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_89.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BoxFundT
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Theorems.hex_18.hex_ae.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_Pmap_Pinv
import Theorems.hex_d0.hex_03.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_Pinv_Pmap
import Theorems.hex_cc.hex_60.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_Pmap_add
import Theorems.hex_13.hex_f2.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_Pmap_mp
import Theorems.hex_99.hex_c3.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_measurable_Pinv
import Theorems.hex_f0.hex_7d.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_Pmap_emb
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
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
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (𝔞 : (FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F)ˣ) :
    (∃ F : Set (InfinitePlace X.B.I.F → ℝ), MeasurableSet F ∧ ∀ v, ∃! a : reLat X 𝔞, (a : InfinitePlace X.B.I.F → ℝ) + v ∈ F) ∧
    ∀ F : Set (InfinitePlace X.B.I.F → ℝ), MeasurableSet F →
      (∀ v, ∃! a : reLat X 𝔞, (a : InfinitePlace X.B.I.F → ℝ) + v ∈ F) →
        volume F = ENNReal.ofReal ((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F) : ℝ) *
          √|(discr D.host.F : ℝ)|) := by
  classical
  let b := fractionalIdealLatticeBasis D.host.F 𝔞
  have hmem : ∀ z : mixedSpace D.host.F, z ∈ Submodule.span ℤ (Set.range b) ↔ Pmap X z ∈ reLat X 𝔞 := by
    intro z
    rw [mem_span_fractionalIdealLatticeBasis]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Pmap_emb]
      exact AddSubgroup.mem_map_of_mem _ hy
    · rintro ⟨y, hy, hyz⟩
      refine ⟨y, hy, ?_⟩
      have e : Pmap X (mixedEmbedding D.host.F y) = Pmap X z := by
        rw [Pmap_emb]
        exact hyz
      have e2 := congrArg (Pinv X) e
      rwa [Pinv_Pmap, Pinv_Pmap] at e2
  have hPinv_add : ∀ u w, Pinv X (u + w) = Pinv X u + Pinv X w := by
    intro u w
    have e : u + w = Pmap X (Pinv X u + Pinv X w) := by
      rw [Pmap_add, Pmap_Pinv, Pmap_Pinv]
    rw [e, Pinv_Pmap]
  have htr : ∀ S : Set (InfinitePlace X.B.I.F → ℝ),
      (∀ v, ∃! a : reLat X 𝔞, (a : InfinitePlace X.B.I.F → ℝ) + v ∈ S) →
      ∀ z, ∃! l : Submodule.span ℤ (Set.range b), l +ᵥ z ∈ Pmap X ⁻¹' S := by
    intro S hS z
    obtain ⟨a, ha, hu⟩ := hS (Pmap X z)
    have hl : Pinv X a ∈ Submodule.span ℤ (Set.range b) := by
      rw [hmem, Pmap_Pinv]
      exact a.2
    refine ⟨⟨Pinv X a, hl⟩, ?_, ?_⟩
    · show Pmap X (Pinv X a + z) ∈ S
      rw [Pmap_add, Pmap_Pinv]
      exact ha
    · rintro ⟨l, hl'⟩ hlS
      change Pmap X (l + z) ∈ S at hlS
      rw [Pmap_add] at hlS
      have e := hu ⟨Pmap X l, (hmem l).1 hl'⟩ hlS
      apply Subtype.ext
      show l = Pinv X a
      rw [← e]
      exact (Pinv_Pmap X l).symm
  have hrev : ∀ T : Set (mixedSpace D.host.F),
      (∀ z, ∃! l : Submodule.span ℤ (Set.range b), l +ᵥ z ∈ T) →
      ∀ v, ∃! a : reLat X 𝔞, (a : InfinitePlace X.B.I.F → ℝ) + v ∈ Pinv X ⁻¹' T := by
    intro T hT v
    obtain ⟨l, hl, hu⟩ := hT (Pinv X v)
    have ha : Pmap X l ∈ reLat X 𝔞 := (hmem l).1 l.2
    refine ⟨⟨Pmap X l, ha⟩, ?_, ?_⟩
    · show Pinv X (Pmap X l + v) ∈ T
      rw [hPinv_add, Pinv_Pmap]
      exact hl
    · rintro ⟨a, ha'⟩ haT
      change Pinv X (a + v) ∈ T at haT
      rw [hPinv_add] at haT
      have hl2 : Pinv X a ∈ Submodule.span ℤ (Set.range b) := by
        rw [hmem, Pmap_Pinv]
        exact ha'
      have e := hu ⟨Pinv X a, hl2⟩ haT
      apply Subtype.ext
      show a = Pmap X l
      rw [← e]
      exact (Pmap_Pinv X a).symm
  haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) (mixedSpace D.host.F) volume :=
    ⟨fun c s _ => measure_preimage_add volume (c : mixedSpace D.host.F) s⟩
  have hFD : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)) (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain b volume
  have hvol : volume (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal ((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F) : ℝ) *
        √|(discr D.host.F : ℝ)|) := by
    rw [volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis,
      IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul,
      ENNReal.ofReal_mul (by exact_mod_cast FractionalIdeal.absNorm_nonneg _), ← ENNReal.ofReal_coe_nnreal]
    congr 2
    first
      | simp [Int.norm_eq_abs]
      | simp [Real.coe_sqrt, Int.norm_eq_abs]
      | (rw [NNReal.coe_sqrt]; simp [Int.norm_eq_abs])
  refine ⟨⟨Pinv X ⁻¹' ZSpan.fundamentalDomain b,
    measurable_Pinv X (ZSpan.fundamentalDomain_measurableSet b),
    hrev _ (fun z => ZSpan.exist_unique_vadd_mem_fundamentalDomain b z)⟩, ?_⟩
  intro F hF hd
  have hF' : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)) (Pmap X ⁻¹' F) volume :=
    IsAddFundamentalDomain.mk' ((Pmap_mp X).measurable hF).nullMeasurableSet (htr F hd)
  rw [← (Pmap_mp X).measure_preimage hF.nullMeasurableSet, hF'.measure_eq hFD, hvol]
end Formalism.L2.SG.Pf.NcReal.JX.CovB
