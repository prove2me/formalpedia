-- Prove2me | Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:29:32.599237+00:00
-- url     : https://prove2.me/theorems/1d9beeab-9771-526a-a684-aaa8c705cc94
-- title:
--   Bun Exists
-- statement:
--   Definitions and structural lemmas for Bun Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BunExists.lean

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_1f.Thm_Formalism_HermitianLattices_Ext_L3_QuadAdj_exists_rep
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_23.hex_4f.Thm_Formalism_L2_SG_Pf_exists_strictFund
import Theorems.hex_4e.hex_e9.Thm_Formalism_L2_SG_Pf_gf_discrete
import Theorems.hex_f8.hex_11.Thm_Formalism_L2_SG_Pf_gf_sc
import Theorems.hex_32.hex_f9.Thm_Formalism_L2_SG_Pf_gf_secondCountable
import Theorems.hex_f4.hex_a4.Thm_Formalism_L2_SG_Pf_kset_open
import Theorems.hex_47.hex_48.Thm_Formalism_L2_SG_Pf_one_mem_kset
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_ea.hex_e2.Thm_Formalism_MainNotions_LeviCoordinates_rr_exists_meas_rep
import Theorems.hex_1e.hex_67.Thm_Formalism_MainNotions_LeviCoordinates_rr_map
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_be.hex_d3.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_right
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite
import Theorems.hex_e9.hex_0a.Thm_Formalism_MainNotions_LeviCoordinates_rr_rep_ae_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_32.hex_ff.Thm_PI_Residue_exists_rep
import Theorems.hex_ec.hex_c5.Thm_PI_WAU_adUnimod_of
import Theorems.hex_e4.hex_ac.Thm_PI_WAU_compact_countable
import Theorems.hex_83.hex_e6.Thm_PI_WAU_kg_subgroup
import Theorems.hex_8a.hex_9c.Thm_PI_WAU_kset_open
import Theorems.hex_15.hex_32.Thm_PI_WAU_maximal_compact_isCompact
import Theorems.hex_15.hex_2a.Thm_PI_WAU_sigmaFinite_of_K
import Theorems.hex_32.hex_3d.Thm_PI_adelic_index_eq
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
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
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
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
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
section PartT
open scoped TensorProduct InnerProductSpace
namespace Formalism.L2.SG.Pf.BunT
structure IPS : Type 1 where
  C : Type
  [n : NormedAddCommGroup C]
  [i : InnerProductSpace ℂ C]
attribute [instance] IPS.n IPS.i
variable {V : Type} (H : V → Type) [∀ v, NormedAddCommGroup (H v)] [∀ v, InnerProductSpace ℂ (H v)]
def tw : List V → IPS
  | [] => ⟨ℂ⟩
  | v :: l => ⟨(tw l).C ⊗[ℂ] H v⟩
def pt : (l : List V) → (∀ v, H v) → (tw H l).C
  | [], _ => (1 : ℂ)
  | v :: l, x => (pt l x ⊗ₜ[ℂ] x v : (tw H l).C ⊗[ℂ] H v)
def op : (l : List V) → (∀ v, H v →L[ℂ] H v) → ((tw H l).C →L[ℂ] (tw H l).C)
  | [], _ => ContinuousLinearMap.id ℂ ℂ
  | v :: l, A => (TensorProduct.mapL (op l A) (A v) : (tw H l).C ⊗[ℂ] H v →L[ℂ] (tw H l).C ⊗[ℂ] H v)
abbrev Cw (l : List V) : Type := UniformSpace.Completion (tw H l).C
def ctens (l : List V) (x : ∀ v, H v) : Cw H l := ((pt H l x : (tw H l).C) : Cw H l)
def cop (l : List V) (A : ∀ v, H v →L[ℂ] H v) : Cw H l →L[ℂ] Cw H l :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := (tw H l).C)).comp (op H l A)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := (tw H l).C))
end Formalism.L2.SG.Pf.BunT
end PartT
section PartM
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
namespace Formalism.L2.SG.Pf.BunM
variable (I : AutInst)
def muF : Measure I.Gf :=
  Measure.haarMeasure ⟨⟨I.Kset, PI.WAU.maximal_compact_isCompact I⟩, by
    rw [(PI.WAU.kset_open I).interior_eq]; exact ⟨1, Formalism.L2.SG.Pf.one_mem_kset I⟩⟩
instance muF_haar : (muF I).IsHaarMeasure := by unfold muF; infer_instance
instance muF_sigma : SigmaFinite (muF I) :=
  PI.WAU.sigmaFinite_of_K I _ inferInstance (PI.WAU.maximal_compact_isCompact I) (PI.WAU.compact_countable I)
instance muF_right : (muF I).IsMulRightInvariant :=
  PI.WAU.adUnimod_of PI.WAU.kg_subgroup PI.WAU.maximal_compact_isCompact PI.WAU.compact_countable
    PI.adelic_index_eq I (muF I) inferInstance
instance gf_sc : SecondCountableTopology I.Gf := Formalism.L2.SG.Pf.gf_secondCountable I
instance muA_sigma : SigmaFinite (I.muA (muF I)) := rr_muA_sigmaFinite I (muF I)
instance muA_left : (I.muA (muF I)).IsMulLeftInvariant := rr_muA_left I (muF I)
instance muA_right : (I.muA (muF I)).IsMulRightInvariant := rr_muA_right I (muF I)
instance gf_disc : DiscreteTopology (rr_GF I) := Formalism.L2.SG.Pf.gf_discrete I
theorem exists_fund : ∃ F : Set I.GA, MeasurableSet F ∧ (∀ y, ∃ γ ∈ rr_GF I, γ * y ∈ F) ∧
    ∀ x ∈ F, ∀ γ ∈ rr_GF I, γ * x ∈ F → γ = 1 :=
  Formalism.L2.SG.Pf.exists_strictFund (rr_GF I)
def fundF : Set I.GA := (exists_fund I).choose
theorem fundF_spec : MeasurableSet (fundF I) ∧ (∀ y, ∃ γ ∈ rr_GF I, γ * y ∈ fundF I) ∧
    ∀ x ∈ fundF I, ∀ γ ∈ rr_GF I, γ * x ∈ fundF I → γ = 1 := (exists_fund I).choose_spec
theorem fundF_isFund (μf : Measure I.Gf) [SigmaFinite μf] : I.IsFundDom (I.muA μf) (fundF I) := by
  obtain ⟨h1, h2, h3⟩ := fundF_spec I
  refine ⟨h1, fun y => h2 y, fun γ hγ hne => ?_⟩
  have : (fun y => γ * y) '' fundF I ∩ fundF I = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨x, hx, rfl⟩ hz
    exact hne (h3 x hx γ hγ hz)
  rw [this, measure_empty]
theorem fundF_FD : rr_FD (I.muA (muF I)) (rr_GF I) (fundF I) := rr_FD_of I (muF I) (fundF I) (fundF_isFund I (muF I))
theorem exists_rep : ∃ r : I.GA → I.GA, Measurable r ∧ ∀ y, ∃ γ ∈ rr_GF I, r y = γ * y ∧ γ * y ∈ fundF I :=
  rr_exists_meas_rep (fundF_FD I)
def repF : I.GA → I.GA := (exists_rep I).choose
theorem repF_meas : Measurable (repF I) := (exists_rep I).choose_spec.1
theorem repF_spec (y : I.GA) : ∃ γ ∈ rr_GF I, repF I y = γ * y ∧ γ * y ∈ fundF I := (exists_rep I).choose_spec.2 y
theorem rep_ae (g : I.GA) :
    (fun x => I.rep (fundF I) (x * g)) =ᵐ[(I.muA (muF I)).restrict (fundF I)] fun x => repF I (x * g) :=
  ae_restrict_of_ae (rr_rep_ae_eq (fundF_FD I) (repF_spec I) g)
theorem repF_mp (g : I.GA) : MeasurePreserving (fun x => repF I (x * g))
    ((I.muA (muF I)).restrict (fundF I)) ((I.muA (muF I)).restrict (fundF I)) := by
  obtain ⟨_, h2⟩ := rr_map (fundF_FD I) g
  refine ⟨(repF_meas I).comp (measurable_mul_const g), ?_⟩
  rw [← Measure.map_congr (rep_ae I g)]
  exact h2
def regR (g : I.GA) : I.L2 (muF I) (fundF I) →L[ℂ] I.L2 (muF I) (fundF I) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x => repF I (x * g)) (repF_mp I g)).toContinuousLinearMap
instance secondCountable_L2_fundamental : SecondCountableTopology (I.L2 (muF I) (fundF I)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance
end Formalism.L2.SG.Pf.BunM
namespace Formalism.L2.SG.Pf.BunM
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
end Formalism.L2.SG.Pf.BunM
end PartM
section PartD
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.SplitPrimeNormLemmas MeasureTheory
open scoped InnerProductSpace
namespace Formalism.L2.SG.Pf.BunD
theorem two_rS_add_two (D : D7) : 2 * D.R.rS + 2 = D.R.m := by
  obtain ⟨t, ht⟩ := D.R.m_even
  have := D.R.two_le_m
  simp only [Ranks.rS]; omega
def v48 (D : D7) (τ : D.what₂.Tau) : Fin (D.R.k - 1) → ℝ := fun i => ((D.hc τ).v i : ℝ)
def b48 (D : D7) (τ : D.what₂.Tau) : Fin (2 * D.R.rS + 2) → ℝ :=
  fun j => ((D.hc τ).b (Fin.cast (two_rS_add_two D) j) : ℝ)
end Formalism.L2.SG.Pf.BunD
end PartD
section PartA
open MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence
open scoped ComplexOrder TensorProduct Classical
namespace Formalism.L2.SG.Pf.BunA
variable (I : AutInst) (g : ℕ) {ψ : I.E ⊗[I.F] Af I.F → ℂ} {r k : ℕ}
  (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
structure FrameOK (ψ : I.E ⊗[I.F] Af I.F → ℂ) : Prop where
  hg : g ≠ 0
  hadd : ∀ x y, ψ (x + y) = ψ x * ψ y
  hint : ∀ x ∈ IntAf I.F I.E, ψ x = 1
  he0 : ∀ a, e0 a ∈ I.Lf
  hf0 : ∀ a, f0 a ∈ I.Lf
  hz0 : z0 ∈ I.Lf
  hbw : ∀ i, bw i ∈ I.Lf
  hbwd : ∀ i, bwd i ∈ I.Lf
  hfe : ∀ a b : Fin r, a ≠ b → ZMod' I g (hA I (f0 a) (e0 b))
  hfz : ∀ a, ZMod' I g (hA I (f0 a) z0)
  hbe : ∀ i a, ZMod' I g (hA I (bwd i) (e0 a))
  hbb : ∀ i j : Fin k, i ≠ j → ZMod' I g (hA I (bwd i) (bw j))
variable {I g e0 f0 z0 bw bwd}
section Grp
variable (h : FrameOK I g e0 f0 z0 bw bwd ψ)
include h
end Grp
section Idem
variable (μf : Measure I.Gf)
def eF (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
    (μf : Measure I.Gf) (ψ : I.E ⊗[I.F] Af I.F → ℂ) : I.Gf → ℂ := fun x =>
  if x ∈ K2set I g e0 z0 bw then star (chi2f I ψ g e0 f0 z0 bw bwd x) / ((μf (K2set I g e0 z0 bw)).toReal : ℂ)
  else 0
local notation "𝔢" => eF I g e0 f0 z0 bw bwd μf ψ
variable (h : FrameOK I g e0 f0 z0 bw bwd ψ)
include h
end Idem
end Formalism.L2.SG.Pf.BunA
end PartA
section PartU
open Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.BunEx
def UnipCore : Prop :=
  ∀ (I : AutInst) (g g₀ : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
    (ew : I.E ⊗[I.F] Af I.F),
    0 < g → g₀ ∣ g → 2 * r + k + 1 ≤ I.n →
    ((∀ a, e0 a ∈ I.Lf ∧ f0 a ∈ I.Lf) ∧ z0 ∈ I.Lf ∧ ∀ i, bw i ∈ I.Lf ∧ bwd i ∈ I.Lf) →
    (∀ a b, ZMod' I g (hA I (e0 a) (e0 b)) ∧ ZMod' I g (hA I (f0 a) (f0 b)) ∧
      ZMod' I g (hA I (e0 a) (f0 b) - if a = b then 1 else 0)) →
    (ZMod' I g (hA I z0 z0 + 1) ∧ ∀ a, ZMod' I g (hA I (e0 a) z0) ∧ ZMod' I g (hA I (f0 a) z0)) →
    (∀ i, ZMod' I g (hA I z0 (bw i)) ∧ ZMod' I g (hA I z0 (bwd i)) ∧
      ∀ a, ZMod' I g (hA I (e0 a) (bw i)) ∧ ZMod' I g (hA I (f0 a) (bw i)) ∧
        ZMod' I g (hA I (e0 a) (bwd i)) ∧ ZMod' I g (hA I (f0 a) (bwd i))) →
    ew * ew = ew → ew * sigA I ew = 0 → ew ∈ IntAf I.F I.E →
    (∀ i, bw i = ew • bw i) → (∀ i, bwd i = sigA I ew • bwd i) →
    (∀ i j, ZMod' I g (hA I (bwd i) (bw j) - if i = j then ew else 0)) →
    (∀ y ∈ I.Lf, InMod I g (Set.range e0 ∪ Set.range f0 ∪ {z0} ∪ Set.range bw ∪ Set.range bwd) y) →
    ∀ x ∈ K2set I g e0 z0 bw, I.UnipMod g₀ x
namespace Unip
section H
variable (I : AutInst) (g : ℕ)
end H
section Exp
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
noncomputable def Rc (w : VA I) : VA I :=
  (∑ a, hA I (f0 a) w • e0 a) + (∑ a, hA I (e0 a) w • f0 a) - hA I z0 w • z0 +
    (∑ i, hA I (bwd i) w • bw i) + ∑ i, hA I (bw i) w • bwd i
end Exp
section Main
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
structure FH (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
    (ew : I.E ⊗[I.F] Af I.F) : Prop where
  mem : (∀ a, e0 a ∈ I.Lf ∧ f0 a ∈ I.Lf) ∧ z0 ∈ I.Lf ∧ ∀ i, bw i ∈ I.Lf ∧ bwd i ∈ I.Lf
  gram : ∀ a b, ZMod' I g (hA I (e0 a) (e0 b)) ∧ ZMod' I g (hA I (f0 a) (f0 b)) ∧
      ZMod' I g (hA I (e0 a) (f0 b) - if a = b then 1 else 0)
  zz : ZMod' I g (hA I z0 z0 + 1) ∧ ∀ a, ZMod' I g (hA I (e0 a) z0) ∧ ZMod' I g (hA I (f0 a) z0)
  W : ∀ i, ZMod' I g (hA I z0 (bw i)) ∧ ZMod' I g (hA I z0 (bwd i)) ∧
      ∀ a, ZMod' I g (hA I (e0 a) (bw i)) ∧ ZMod' I g (hA I (f0 a) (bw i)) ∧
        ZMod' I g (hA I (e0 a) (bwd i)) ∧ ZMod' I g (hA I (f0 a) (bwd i))
  orth : ew * sigA I ew = 0
  bw_w : ∀ i, bw i = ew • bw i
  bwd_w : ∀ i, bwd i = sigA I ew • bwd i
  dual : ∀ i j, ZMod' I g (hA I (bwd i) (bw j) - if i = j then ew else 0)
  span : ∀ y ∈ I.Lf, InMod I g (Set.range e0 ∪ Set.range f0 ∪ {z0} ∪ Set.range bw ∪ Set.range bwd) y
end Main
section Chain
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
end Chain
section Fin
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
def Gs (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I) (s : ℕ) : Set (VA I) :=
  e0 '' {b | b.1 + 1 ≤ s} ∪ {v | v = z0 ∧ r + 1 ≤ s} ∪ bw '' {j | r + 2 + j.1 ≤ s} ∪
    bwd '' {j | r + 1 + k ≤ s + j.1} ∪ f0 '' {b | 2 * r + 1 + k ≤ s + b.1}
end Fin
end Unip
end Formalism.L2.SG.Pf.BunEx
end PartU
section PartX
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace Classical
namespace Formalism.L2.SG.Pf.BunEx
variable {D : D7}
end Formalism.L2.SG.Pf.BunEx
namespace Formalism.L2.SG.Pf.BunEx
variable {D : D7}
end Formalism.L2.SG.Pf.BunEx
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.BunEx
end Formalism.L2.SG.Pf
end PartX


