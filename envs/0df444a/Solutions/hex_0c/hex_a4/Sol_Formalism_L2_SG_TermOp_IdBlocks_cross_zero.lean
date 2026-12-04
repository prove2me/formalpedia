-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.cross_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:07:55.302145+00:00
-- url     : https://prove2.me/submissions/89a98e24-ef5e-41c4-8b6a-ec983fcf223c

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_4c.hex_c7.Thm_Formalism_L2_SG_TermOp_IdBlocks_fund_vol
import Theorems.hex_68.hex_66.Thm_Formalism_L2_SG_TermOp_IdBlocks_weil_complex
import Theorems.hex_d3.hex_45.Thm_Formalism_L2_SG_TermOp_IdBlocks_schur_cross
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G V V' : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [TopologicalSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (μG μN μH ν : Measure G) [SFinite μN] [IsFiniteMeasure μH]
    (S N H Γ Ω : Set G) (π : G → (V →L[ℂ] V)) (σ : G → (V' →L[ℂ] V')) (ψ : G → ℂ) (W : G → V) (W' : G → V')
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = ∫⁻ x, (∫⁻ s, f (s * x) ∂((μN.prod μH).map (fun p => p.1 * p.2))) ∂ν)
    (hNS : N ⊆ S) (hHS : H ⊆ S) (hNH : ∀ n ∈ N, ∀ h ∈ H, n * h ∈ S)
    (hπm : ∀ a ∈ S, ∀ b ∈ S, π (a * b) = π a * π b) (hπN : ∀ n ∈ N, π n = 1)
    (hσm : ∀ a ∈ S, ∀ b ∈ S, σ (a * b) = σ a * σ b) (hσN : ∀ n ∈ N, σ n = 1)
    (hπu : ∀ g ∈ H, ∀ x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hσu : ∀ g ∈ H, ∀ x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hψ : ∀ s ∈ S, ‖ψ s‖ = 1)
    (hW : ∀ s ∈ S, ∀ x, W (s * x) = ψ s • π s (W x)) (hW' : ∀ s ∈ S, ∀ x, W' (s * x) = ψ s • σ s (W' x))
    (hWc : Continuous W) (hW'c : Continuous W')
    (hN : μN Nᶜ = 0) (hH : μH Hᶜ = 0) (hHi : ∀ g ∈ H, μH.map (fun x => g * x) = μH)
    (hπs : ∀ x, AEStronglyMeasurable (fun g => π g x) μH) (hσs : ∀ x, AEStronglyMeasurable (fun g => σ g x) μH)
    (hne : ∀ T : V' →ₗ[ℂ] V, (∀ h ∈ H, ∀ x, T (σ h x) = π h (T x)) → T = 0)
    (hc : Γ.Countable) (hmul : ∀ a ∈ Γ, ∀ b ∈ Γ, a * b ∈ Γ) (hinv : ∀ a ∈ Γ, a⁻¹ ∈ Γ)
    (hNi : ∀ a ∈ Γ, μN.map (fun x => a * x) = μN) (hΩ : IsFundL Γ Ω)
    (hint : IntegrableOn (fun x => (innerSL ℂ (W' x)).smulRight (W x)) Ω μG) :
    ∫ x in Ω, (innerSL ℂ (W' x)).smulRight (W x) ∂μG = 0 := by
  ext η
  refine ext_inner_left ℂ fun ξ => ?_
  rw [ContinuousLinearMap.integral_apply hint η, ← integral_inner (hint.apply_continuousLinearMap η) ξ]
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right]
  set g0 : G → ℂ := fun x => starRingEnd ℂ ⟪W x, ξ⟫_ℂ * ⟪W' x, η⟫_ℂ with hg0
  have e0 : ∀ x, ⟪ξ, ((innerSL ℂ (W' x)).smulRight (W x)) η⟫_ℂ = g0 x := by
    intro x
    simp only [hg0, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right]
    rw [inner_conj_symm]
    ring
  simp_rw [e0]
  have hg0c : Continuous g0 :=
    (Complex.continuous_conj.comp (hWc.inner continuous_const)).mul (hW'c.inner continuous_const)
  set g : G → ℂ := Ω.indicator g0 with hgdef
  have hgm : Measurable g := hg0c.measurable.indicator hΩ.1
  have hgi : Integrable g μG := by
    refine (integrable_indicator_iff hΩ.1).2 ?_
    have := (hint.apply_continuousLinearMap η).const_inner (𝕜 := ℂ) ξ
    exact this.congr (Filter.Eventually.of_forall fun x => e0 x)
  rw [← integral_indicator hΩ.1]
  obtain ⟨hae, heq⟩ := weil_complex μG ((μN.prod μH).map (fun p => p.1 * p.2)) ν hweil g hgm hgi
  rw [heq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with x hx
  have hxp : Integrable (fun p : G × G => g (p.1 * p.2 * x)) (μN.prod μH) :=
    (integrable_map_measure hx.1 measurable_mul.aemeasurable).1 hx
  rw [integral_map measurable_mul.aemeasurable hx.1]
  rw [integral_prod_symm (fun p : G × G => g (p.1 * p.2 * x)) hxp]
  have hHa : ∀ᵐ h ∂μH, h ∈ H := by rw [ae_iff]; exact hH
  have hNa : ∀ᵐ n ∂μN, n ∈ N := by rw [ae_iff]; exact hN
  have hin : ∀ᵐ h ∂μH, ∫ n, g (n * h * x) ∂μN =
      (μN Ω).toReal * (starRingEnd ℂ ⟪π h (W x), ξ⟫_ℂ * ⟪σ h (W' x), η⟫_ℂ) := by
    filter_upwards [hHa] with h hh
    have e1 : ∀ᵐ n ∂μN, g (n * h * x) = {n | n * (h * x) ∈ Ω}.indicator
        (fun _ => starRingEnd ℂ ⟪π h (W x), ξ⟫_ℂ * ⟪σ h (W' x), η⟫_ℂ) n := by
      filter_upwards [hNa] with n hn
      have hnh : n * h ∈ S := hNH n hn h hh
      have hmem : (n ∈ {n | n * (h * x) ∈ Ω}) ↔ n * h * x ∈ Ω := by simp [mul_assoc]
      by_cases h1 : n * h * x ∈ Ω
      · rw [Set.indicator_of_mem (hmem.2 h1), hgdef, Set.indicator_of_mem h1]
        simp only [hg0]
        rw [hW _ hnh, hW' _ hnh, hπm _ (hNS hn) _ (hHS hh), hσm _ (hNS hn) _ (hHS hh), hπN n hn, hσN n hn,
          one_mul, one_mul, inner_smul_left, inner_smul_left, map_mul, Complex.conj_conj]
        have hψ1 : ψ (n * h) * starRingEnd ℂ (ψ (n * h)) = 1 := by
          rw [Complex.mul_conj', hψ _ hnh]; simp
        calc ψ (n * h) * starRingEnd ℂ ⟪(π h) (W x), ξ⟫_ℂ * (starRingEnd ℂ (ψ (n * h)) * ⟪(σ h) (W' x), η⟫_ℂ)
            = (ψ (n * h) * starRingEnd ℂ (ψ (n * h))) *
                (starRingEnd ℂ ⟪(π h) (W x), ξ⟫_ℂ * ⟪(σ h) (W' x), η⟫_ℂ) := by ring
          _ = _ := by rw [hψ1, one_mul]
      · rw [Set.indicator_of_notMem (fun h2 => h1 (hmem.1 h2)), hgdef, Set.indicator_of_notMem h1]
    rw [integral_congr_ae e1, integral_indicator_const (s := {n | n * (h * x) ∈ Ω}) _ ((measurable_mul_const (h * x)) hΩ.1),
      Measure.real, fund_vol Γ Ω μN hc hmul hinv hNi hΩ, Complex.real_smul]
  rw [integral_congr_ae hin, integral_const_mul,
    schur_cross H π σ μH hH (fun a ha b hb => hπm a (hHS ha) b (hHS hb)) (fun a ha b hb => hσm a (hHS ha) b (hHS hb))
      hπu hσu hHi (fun g => measurable_const_mul g) hπs hσs hne (W x) ξ (W' x) η, mul_zero]
  rfl
end Formalism.L2.SG.TermOp.IdBlocks
