-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Slab.double_coset_single_unfolding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:51:50.808809+00:00
-- url     : https://prove2.me/submissions/21364465-971b-460a-9928-cadd20524f3e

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
import Theorems.hex_8b.hex_7d.Thm_Formalism_L2_SG_Pf_Slab_countable_of_sub
import Theorems.hex_03.hex_bd.Thm_Formalism_L2_SG_Pf_Slab_dcSingleE
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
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
import Theorems.hex_dc.hex_6d.Thm_PI_PoincareSeriesInner_W_measurable_part
import Theorems.hex_96.hex_ed.Thm_PI_PoincareSeriesInner_W_part_le
import Theorems.hex_af.hex_c7.Thm_PI_PoincareSeriesInner_W_part_ne_top
import Theorems.hex_d6.hex_a8.Thm_PI_PoincareSeriesInner_W_poinc_split
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_b1.hex_af.Thm_PI_PoincareSeriesInner_W_toReal_int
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Slab
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
open PI.PoincareSeriesInner.W
namespace Formalism.L2.SG.Pf.Slab
theorem _root_.solution : Formalism.L2.SG.TermOp.KExpCut.DCSingle := by
  intro G _ _ _ μ _ _ Γ S S' _ hS hS' D' hD' R hR Fs hFs F hF f g hfm hgm hfi hgi hfin hsum
  set ψ : G → ℂ := fun x => conj (g x) with hψdef
  have hψm : Measurable ψ := Complex.continuous_conj.measurable.comp hgm
  have hψi : ∀ s ∈ S', ∀ y, ψ (s * y) = ψ y := fun s hs y => by simp only [ψ, hgi s hs y]
  have hψn : ∀ x, ‖ψ x‖ₑ = ‖g x‖ₑ := fun x => by
    rw [← ofReal_norm, ← ofReal_norm]; simp only [ψ, Complex.norm_conj]
  have hconj : ∀ x, conj (∑' δ : D', g ((δ : G) * x)) = poinc D' ψ x := fun x => by
    simp only [poinc, ψ, starRingEnd_apply]; exact tsum_star
  have hgs : ∀ x, ∑' δ : D', ‖ψ ((δ : G) * x)‖ₑ ≠ ⊤ := fun x => by
    simp_rw [hψn]
    have := (hsum x).toNNReal
    rw [← ENNReal.tsum_coe_ne_top_iff_summable] at this
    refine ne_of_eq_of_ne (tsum_congr fun δ => ?_) this
    rw [← ofReal_norm]
    rfl
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → G → ℝ≥0∞, u = fun k x => part k (f x) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 4 → G → ℝ≥0∞, w = fun k x => part k (ψ x) := ⟨_, rfl⟩
  have hum : ∀ k, Measurable (u k) := fun k => by rw [hu]; exact (measurable_part k).comp hfm
  have hwm : ∀ k, Measurable (w k) := fun k => by rw [hw]; exact (measurable_part k).comp hψm
  have hui : ∀ k, ∀ s ∈ S, ∀ y : G, u k (s * y) = u k y := fun k s hs y => by
    rw [hu]; simp only [hfi s hs y]
  have hwi : ∀ k, ∀ s ∈ S', ∀ y : G, w k (s * y) = w k y := fun k s hs y => by
    rw [hw]; simp only [hψi s hs y]
  have hut : ∀ k x, u k x ≠ ⊤ := fun k x => by rw [hu]; exact part_ne_top _ _
  have hwt : ∀ k x, w k x ≠ ⊤ := fun k x => by rw [hw]; exact part_ne_top _ _
  have hule : ∀ k x, u k x ≤ ‖f x‖ₑ := fun k x => by rw [hu]; exact part_le _ _
  have hwle : ∀ k x, w k x ≤ ‖g x‖ₑ := fun k x => by rw [hw, ← hψn]; exact part_le _ _
  have hWle : ∀ k x, ∑' δ : D', w k ((δ : G) * x) ≤ ∑' δ : D', ‖ψ ((δ : G) * x)‖ₑ := fun k x =>
    ENNReal.tsum_le_tsum fun δ => by rw [hw]; exact part_le _ _
  have hWt : ∀ k x, ∑' δ : D', w k ((δ : G) * x) ≠ ⊤ := fun k x =>
    ne_top_of_le_ne_top (hgs x) (hWle k x)
  have hD'c : Countable D' := countable_of_sub Γ D' hD'.1
  have hWm : ∀ k, Measurable fun x => ∑' δ : D', w k ((δ : G) * x) :=
    fun k => Measurable.ennreal_tsum fun δ => (hwm k).comp (measurable_const_mul _)
  have hsf : ∀ x, f x = ∑ k, cf k * ((u k x).toReal : ℂ) := fun x => by rw [hu]; exact split (f x)
  have hsψ : ∀ x, ψ x = ∑ k, cf k * ((w k x).toReal : ℂ) := fun x => by rw [hw]; exact split (ψ x)
  have hprod : ∀ x, f x * poinc D' ψ x = ∑ k, ∑ l, cf k * cf l *
      (((u k x * (∑' δ : D', w l ((δ : G) * x)))).toReal : ℂ) := by
    intro x
    rw [hsf x, poinc_split D' w ψ hsψ hWt x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.toReal_mul, Complex.ofReal_mul]
    ring
  have hprodR : ∀ (r x : G), f x * ψ (r⁻¹ * x) = ∑ k, ∑ l, cf k * cf l *
      (((u k x * w l (r⁻¹ * x))).toReal : ℂ) := by
    intro r x
    rw [hsf x, hsψ (r⁻¹ * x), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.toReal_mul, Complex.ofReal_mul]
    ring
  have hDC : ∀ k l, (∫⁻ x in F, u k x * ∑' δ : D', w l ((δ : G) * x) ∂μ)
      = ∑' r : R, ∫⁻ x in Fs r, u k x * w l ((r : G)⁻¹ * x) ∂μ := fun k l =>
    dcSingleE μ Γ S S' hS hS' D' hD' R hR Fs hFs F hF (u k) (w l) (hum k) (hwm l) (hui k) (hwi l)
  have hSkl : ∀ k l, ∑' r : R, ∫⁻ x in Fs r, u k x * w l ((r : G)⁻¹ * x) ∂μ ≠ ⊤ := fun k l =>
    ne_top_of_le_ne_top hfin.ne (ENNReal.tsum_le_tsum fun r => lintegral_mono fun x =>
      mul_le_mul' (hule k x) (hwle l _))
  have hXkl : ∀ k l, (∫⁻ x in F, u k x * ∑' δ : D', w l ((δ : G) * x) ∂μ) ≠ ⊤ := fun k l => by
    rw [hDC k l]; exact hSkl k l
  have hIkl : ∀ k l (r : R), ∫⁻ x in Fs r, u k x * w l ((r : G)⁻¹ * x) ∂μ ≠ ⊤ :=
    fun k l r => ENNReal.ne_top_of_tsum_ne_top (hSkl k l) r
  have hL := fun k l => toReal_int (ν := μ.restrict F)
    (f := fun x => u k x * ∑' δ : D', w l ((δ : G) * x))
    (((hum k).mul (hWm l)).aemeasurable) (hXkl k l) (fun x => ENNReal.mul_ne_top (hut k x) (hWt l x))
  have hR' := fun k l (r : R) => toReal_int (ν := μ.restrict (Fs r))
    (f := fun x => u k x * w l ((r : G)⁻¹ * x))
    (((hum k).mul ((hwm l).comp (measurable_const_mul _))).aemeasurable) (hIkl k l r)
    (fun x => ENNReal.mul_ne_top (hut k x) (hwt l _))
  have hfun : (fun x => f x * conj (∑' δ : D', g ((δ : G) * x))) = fun x => ∑ k, ∑ l, cf k * cf l *
      (((u k x * (∑' δ : D', w l ((δ : G) * x)))).toReal : ℂ) := by
    funext x; rw [hconj x]; exact hprod x
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, hfun]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (hL k l).1.const_mul _
  · have hLHS : (∫ x in F, f x * conj (∑' δ : D', g ((δ : G) * x)) ∂μ) = ∑ k, ∑ l, cf k * cf l *
        ∑' r : R, (((∫⁻ x in Fs r, u k x * w l ((r : G)⁻¹ * x) ∂μ).toReal : ℝ) : ℂ) := by
      rw [hfun, integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [integral_const_mul, (hL k l).2, hDC k l,
            ENNReal.tsum_toReal_eq (hIkl k l), Complex.ofReal_tsum]
        · intro l _; exact (hL k l).1.const_mul _
      · intro k _; exact integrable_finsetSum _ fun l _ => (hL k l).1.const_mul _
    have hRHS : ∀ r : R, (∫ x in Fs r, f x * conj (g ((r : G)⁻¹ * x)) ∂μ) = ∑ k, ∑ l, cf k * cf l *
        (((∫⁻ x in Fs r, u k x * w l ((r : G)⁻¹ * x) ∂μ).toReal : ℝ) : ℂ) := by
      intro r
      have e : (fun x => f x * conj (g ((r : G)⁻¹ * x))) = fun x => f x * ψ ((r : G)⁻¹ * x) := rfl
      rw [e]
      simp_rw [hprodR]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [integral_const_mul]
          exact congrArg _ (hR' k l r).2
        · intro l _; exact (hR' k l r).1.const_mul _
      · intro k _; exact integrable_finsetSum _ fun l _ => (hR' k l r).1.const_mul _
    have hsum' : ∀ k l, Summable fun r : R =>
        (((∫⁻ x in Fs r, u k x * w l ((r : G)⁻¹ * x) ∂μ).toReal : ℝ) : ℂ) := fun k l =>
      (Complex.summable_ofReal).2 (ENNReal.summable_toReal (hSkl k l))
    rw [hLHS, tsum_congr hRHS, Summable.tsum_finsetSum
      (fun k _ => summable_sum fun l _ => (hsum' k l).mul_left _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Summable.tsum_finsetSum (fun l _ => (hsum' k l).mul_left _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tsum_mul_left]
end Formalism.L2.SG.Pf.Slab
