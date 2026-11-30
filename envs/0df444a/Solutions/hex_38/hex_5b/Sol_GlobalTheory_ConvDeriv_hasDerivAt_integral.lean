-- Prove2me | solution 1 for GlobalTheory.ConvDeriv.hasDerivAt_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:20:45.598289+00:00
-- url     : https://prove2.me/submissions/efcfc0b8-cf42-473a-9b08-dcd21ab54ad5

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr
import Theorems.hex_b4.hex_61.Thm_GlobalTheory_ConvDeriv_deriv_eq_zero
import Theorems.hex_04.hex_05.Thm_GlobalTheory_ConvDeriv_hasDerivAt_shift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_uMat_expU
import Theorems.hex_e0.hex_3f.Thm_GlobalTheory_RightRegFund_Good_mul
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.uMat_expU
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.ConvDeriv
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
private lemma integrable_smul_of_bounded_compactSupport [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : G → ℂ} {M : ℝ}
    (hφ : Continuous φ) (hM : ∀ z, ‖φ z‖ ≤ M) {K : Set G} (hK : IsCompact K) (hφK : ∀ z ∉ K, φ z = 0)
    {f : G → V} (hf : AEStronglyMeasurable f μ) (hfK : IntegrableOn f K μ) :
    Integrable (fun z => φ z • f z) μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  refine Integrable.mono' (((integrable_indicator_iff hKm).2 hfK).norm.const_mul M)
    (hφ.aestronglyMeasurable.smul hf) (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz, norm_smul]
    exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
  · rw [hφK z hz, _root_.zero_smul, norm_zero, Set.indicator_of_notMem hz, norm_zero, mul_zero]
end General
end GlobalTheory.ConvDeriv
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvDeriv
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.ConvDeriv
theorem _root_.solution [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {c : ℝ → G} (hc : Continuous c) (h0 : c 0 = 1) (ha : ∀ a b, c (a + b) = c a * c b) {ψ ψ' : G → ℂ}
    (hψ : Continuous ψ) (hψ' : Continuous ψ') (hs : HasCompactSupport ψ)
    (hd : ∀ y, HasDerivAt (fun t => ψ ((c t)⁻¹ * y)) (ψ' y) 0)
    {f : G → V} (hf : AEStronglyMeasurable f μ) (hi : ∀ K, IsCompact K → IntegrableOn f K μ) (x : G) :
    HasDerivAt (fun t => ∫ z, ψ ((x * c t)⁻¹ * z) • f z ∂μ) (∫ z, ψ' (x⁻¹ * z) • f z ∂μ) 0 := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hs
  have hz' : ∀ w, w ∉ tsupport ψ → ψ' w = 0 := fun w hw => deriv_eq_zero hc h0 hd hw
  obtain ⟨M', hM'⟩ := hψ'.bounded_above_of_compact_support (HasCompactSupport.intro hs.isCompact hz')
  obtain ⟨Kb, hKbc, hmem⟩ : ∃ Kb : Set G, IsCompact Kb ∧
      ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ z, (c t)⁻¹ * (x⁻¹ * z) ∈ tsupport ψ → z ∈ Kb := by
    refine ⟨(fun p : G × G => x * p.1 * p.2) '' ((c '' Metric.closedBall (0 : ℝ) 1) ×ˢ tsupport ψ),
      (((isCompact_closedBall 0 1).image hc).prod hs.isCompact).image
        ((continuous_const.mul continuous_fst).mul continuous_snd), ?_⟩
    intro t ht z hz
    exact ⟨(c t, (c t)⁻¹ * (x⁻¹ * z)), ⟨⟨t, Metric.ball_subset_closedBall ht, rfl⟩, hz⟩, by simp [mul_assoc]⟩
  have hfun : (fun t => ∫ z, ψ ((x * c t)⁻¹ * z) • f z ∂μ) =
      fun t => ∫ z, ψ ((c t)⁻¹ * (x⁻¹ * z)) • f z ∂μ := by
    funext t
    congr 1
    funext z
    rw [_root_.mul_inv_rev, mul_assoc]
  have hlim : (∫ z, ψ' (x⁻¹ * z) • f z ∂μ) = ∫ z, ψ' ((c 0)⁻¹ * (x⁻¹ * z)) • f z ∂μ := by
    simp [h0]
  rw [hfun, hlim]
  have hcz : ∀ t, Continuous fun z : G => (c t)⁻¹ * (x⁻¹ * z) := fun t =>
    continuous_const.mul (continuous_const.mul continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => ψ ((c t)⁻¹ * (x⁻¹ * z)) • f z)
    (F' := fun t z => ψ' ((c t)⁻¹ * (x⁻¹ * z)) • f z)
    (bound := fun z => M' * ‖Kb.indicator f z‖) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun t => (hψ.comp (hcz t)).aestronglyMeasurable.smul hf)
    ?_ ((hψ'.comp (hcz 0)).aestronglyMeasurable.smul hf) ?_ ?_ ?_).2
  · exact integrable_smul_of_bounded_compactSupport μ (hψ.comp (hcz 0)) (fun z => hM _) hKbc
      (fun z hz => by
        show ψ ((c 0)⁻¹ * (x⁻¹ * z)) = 0
        exact image_eq_zero_of_notMem_tsupport fun h => hz (hmem 0 (Metric.mem_ball_self one_pos) z h))
      hf (hi _ hKbc)
  · refine Filter.Eventually.of_forall fun z t ht => ?_
    show ‖ψ' ((c t)⁻¹ * (x⁻¹ * z)) • f z‖ ≤ M' * ‖Kb.indicator f z‖
    by_cases hw : (c t)⁻¹ * (x⁻¹ * z) ∈ tsupport ψ
    · rw [Set.indicator_of_mem (hmem t ht z hw), norm_smul]
      exact mul_le_mul_of_nonneg_right (hM' _) (norm_nonneg _)
    · rw [hz' _ hw, _root_.zero_smul, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hM' 1)) (norm_nonneg _)
  · exact ((integrable_indicator_iff hKbc.isClosed.measurableSet).2 (hi _ hKbc)).norm.const_mul M'
  · exact Filter.Eventually.of_forall fun z t _ => (hasDerivAt_shift ha hd (x⁻¹ * z) t).smul_const (f z)
end GlobalTheory.ConvDeriv
