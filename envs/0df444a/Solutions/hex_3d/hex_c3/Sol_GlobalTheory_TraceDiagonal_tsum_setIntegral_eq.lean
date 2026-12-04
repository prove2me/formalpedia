-- Prove2me | solution 1 for GlobalTheory.TraceDiagonal.tsum_setIntegral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:25.953211+00:00
-- url     : https://prove2.me/submissions/c734411a-b9cf-479b-a7eb-dba2c5e56495

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_b3.hex_e9.Thm_GlobalTheory_TraceDiagonal_inner_projSum
import Theorems.hex_89.hex_e5.Thm_GlobalTheory_TraceDiagonal_norm_projSum_le
import Theorems.hex_1f.hex_7a.Thm_GlobalTheory_TraceDiagonal_tendsto_inner_of_dense
import Theorems.hex_ce.hex_3c.Thm_GlobalTheory_TraceDiagonal_dense_continuous
import Theorems.hex_9e.hex_21.Thm_GlobalTheory_TraceDiagonal_exists_partitions
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_Cusp_Cocompact_measure_ne_top
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open MeasureTheory ContinuousLinearMap Filter GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
open scoped InnerProductSpace Topology ComplexConjugate
open GlobalTheory GlobalTheory.TraceDiagonal
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable [IsFiniteMeasure ν]
variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : X → Y}
variable [SecondCountableTopology Y]
namespace GlobalTheory.TraceDiagonal
theorem _root_.solution (hs : MeasurableEmbedding s) {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {k : Y × Y → ℂ}
    (hk : Continuous k) (hT : ∀ φ : Lp ℂ 2 ν, T φ =ᵐ[ν] fun x => ∫ y, k (s x, s y) * φ y ∂ν)
    {ι : Type*} {a b : ι → Lp ℂ 2 ν} (h : Summable fun j => ‖b j‖ * ‖a j‖)
    (hab : ∀ ψ φ, HasSum (fun j => ⟪ψ, a j⟫_ℂ * ⟪b j, φ⟫_ℂ) ⟪ψ, T φ⟫_ℂ)
    {Ω : Set Y} (hΩ : IsCompact Ω) {E : Set X} (hE : MeasurableSet E) (hEΩ : E ⊆ s ⁻¹' Ω) :
    ∑' j, ∫ x in E, ⟪b j x, a j x⟫_ℂ ∂ν = ∫ x in E, k (s x, s x) ∂ν := by
  classical
  have core1 : ∀ {A : Set X} (hA : MeasurableSet A) (v : Lp ℂ 2 ν),
      v = indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ) →
      ⟪v, T v⟫_ℂ = ∫ x in A, ∫ y in A, k (s x, s y) ∂ν ∂ν := by
    intro A hA v hv
    subst hv
    rw [L2.inner_indicatorConstLp_one]
    refine integral_congr_ae (ae_restrict_of_ae ((hT (indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ))).mono
      fun x hx => ?_))
    rw [hx]
    dsimp only
    rw [← integral_indicator hA]
    refine integral_congr_ae ((indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top ν A)
      (c := (1 : ℂ))).mono fun y hy => ?_)
    dsimp only
    rw [hy]
    by_cases hy' : y ∈ A <;> simp [hy']
  have core2 : ∀ {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (v w : Lp ℂ 2 ν),
      v = indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ) →
      w = indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ) → ⟪v, w⟫_ℂ = (ν.real (B ∩ A) : ℂ) := by
    intro A B hA hB v w hv hw
    subst hv hw
    rw [L2.inner_indicatorConstLp_one, setIntegral_indicatorConstLp hA]
    simp
  have core3 : ∀ {A : Set X} (hA : MeasurableSet A) {g h : Y → ℂ} {β α : Lp ℂ 2 ν},
      (β =ᵐ[ν] fun x => g (s x)) → (α =ᵐ[ν] fun x => h (s x)) → ∀ v : Lp ℂ 2 ν,
      v = indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ) →
      ⟪v, α⟫_ℂ * ⟪β, v⟫_ℂ = ∫ x in A, ∫ y in A, starRingEnd ℂ (g (s x)) * h (s y) ∂ν ∂ν := by
    intro A hA g h β α hβ hα v hv
    subst hv
    rw [← inner_conj_symm β, L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one,
      integral_congr_ae (ae_restrict_of_ae hα), integral_congr_ae (ae_restrict_of_ae hβ), ← integral_conj]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
    ring
  obtain ⟨n, A, hAm, hAd, hlim⟩ := exists_partitions (ν := ν) hs.measurable hΩ hE hEΩ
  obtain ⟨v, hv⟩ : ∃ v : ∀ m, Fin (n m) → Lp ℂ 2 ν,
      ∀ m i, v m i = indicatorConstLp 2 (hAm m i) (measure_ne_top ν _) (1 : ℂ) := ⟨_, fun _ _ => rfl⟩
  have hvv : ∀ m i, ⟪v m i, v m i⟫_ℂ = ((fun i => ν.real (A m i)) i : ℂ) := by
    intro m i
    rw [core2 (hAm m i) (hAm m i) _ _ (hv m i) (hv m i), Set.inter_self]
  have hvo : ∀ m i j, i ≠ j → ⟪v m i, v m j⟫_ℂ = 0 := by
    intro m i j hij
    rw [core2 (hAm m i) (hAm m j) _ _ (hv m i) (hv m j), ((hAd m hij).symm).inter_eq]
    simp
  have hP : ∀ m, ‖projSum (v m) (fun i => ν.real (A m i))‖ ≤ 1 := fun m =>
    norm_projSum_le (hvv m) (hvo m)

  have h1 : Tendsto (fun m => ∑ i, ((ν.real (A m i) : ℝ) : ℂ)⁻¹ * ⟪v m i, T (v m i)⟫_ℂ) atTop
      (𝓝 (∫ x in E, k (s x, s x) ∂ν)) := by
    refine (hlim k hk).congr fun m => Finset.sum_congr rfl fun i _ => ?_
    rw [core1 (hAm m i) _ (hv m i)]

  have h2 : ∀ m, ∑ i, ((ν.real (A m i) : ℝ) : ℂ)⁻¹ * ⟪v m i, T (v m i)⟫_ℂ =
      ∑' j, ⟪b j, projSum (v m) (fun i => ν.real (A m i)) (a j)⟫_ℂ := by
    intro m
    have hs' : HasSum (fun j => ∑ i, ((ν.real (A m i) : ℝ) : ℂ)⁻¹ * (⟪v m i, a j⟫_ℂ * ⟪b j, v m i⟫_ℂ))
        (∑ i, ((ν.real (A m i) : ℝ) : ℂ)⁻¹ * ⟪v m i, T (v m i)⟫_ℂ) :=
      hasSum_sum fun i _ => (hab (v m i) (v m i)).mul_left _
    rw [← hs'.tsum_eq]
    simp_rw [inner_projSum]

  have hq : Continuous (Function.uncurry fun (β α : Lp ℂ 2 ν) => ∫ x in E, ⟪β x, α x⟫_ℂ ∂ν) := by
    have heq : (Function.uncurry fun (β α : Lp ℂ 2 ν) => ∫ x in E, ⟪β x, α x⟫_ℂ ∂ν) =
        fun p : Lp ℂ 2 ν × Lp ℂ 2 ν => ⟪LpToLpRestrictCLM X ℂ ℂ ν 2 E p.1, LpToLpRestrictCLM X ℂ ℂ ν 2 E p.2⟫_ℂ := by
      funext p
      simp only [Function.uncurry]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [LpToLpRestrictCLM_coeFn ℂ E p.1, LpToLpRestrictCLM_coeFn ℂ E p.2] with x hx1 hx2
      rw [hx1, hx2]
    rw [heq]
    exact ((LpToLpRestrictCLM X ℂ ℂ ν 2 E).continuous.comp continuous_fst).inner
      ((LpToLpRestrictCLM X ℂ ℂ ν 2 E).continuous.comp continuous_snd)
  have hS : ∀ β ∈ {a : Lp ℂ 2 ν | ∃ g : Y → ℂ, Continuous g ∧ a =ᵐ[ν] fun x => g (s x)},
      ∀ α ∈ {a : Lp ℂ 2 ν | ∃ g : Y → ℂ, Continuous g ∧ a =ᵐ[ν] fun x => g (s x)},
      Tendsto (fun m => ⟪β, projSum (v m) (fun i => ν.real (A m i)) α⟫_ℂ) atTop
        (𝓝 (∫ x in E, ⟪β x, α x⟫_ℂ ∂ν)) := by
    rintro β ⟨g, hg, hβ⟩ α ⟨h, hh, hα⟩
    have hk' : Continuous fun p : Y × Y => starRingEnd ℂ (g p.1) * h p.2 :=
      (Complex.continuous_conj.comp (hg.comp continuous_fst)).mul (hh.comp continuous_snd)
    have hE' : ∫ x in E, ⟪β x, α x⟫_ℂ ∂ν = ∫ x in E, starRingEnd ℂ (g (s x)) * h (s x) ∂ν := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hβ, hα] with x hx1 hx2
      rw [hx1, hx2]
      simp [mul_comm]
    rw [hE']
    refine (hlim _ hk').congr fun m => ?_
    rw [inner_projSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [core3 (hAm m i) hβ hα _ (hv m i)]
  have h3 : Tendsto (fun m => ∑' j, ⟪b j, projSum (v m) (fun i => ν.real (A m i)) (a j)⟫_ℂ) atTop
      (𝓝 (∑' j, ∫ x in E, ⟪b j x, a j x⟫_ℂ ∂ν)) := by
    refine tendsto_tsum_of_dominated_convergence h
      (fun j => tendsto_inner_of_dense hP (dense_continuous hs) hq hS (b j) (a j))
      (Filter.Eventually.of_forall fun m j => ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((projSum (v m) _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hP m))
  exact tendsto_nhds_unique (h3.congr fun m => (h2 m).symm) h1
end GlobalTheory.TraceDiagonal
