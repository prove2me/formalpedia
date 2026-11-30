-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.step_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:19:37.526623+00:00
-- url     : https://prove2.me/submissions/52f8bd92-8a24-464e-aae2-c620b1c3dd85

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_2a.hex_93.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_nonneg
import Theorems.hex_3c.hex_31.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_cont
import Theorems.hex_60.hex_5a.Thm_GlobalTheory_CompanionTheory_LineChainProof_energy_ge
import Theorems.hex_8f.hex_84.Thm_GlobalTheory_CompanionTheory_LineChainProof_iint_mono
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
variable {u g : ℝ → ℂ} {z : ℂ} {R a : ℝ}
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution (hae : z.re + R = a) (ha : 0 < a) (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (z * u t + g t) t)
    (iu : IntegrableOn (wt R u) (Ioi 0)) {P : ℝ}
    (hP : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, wt R g t ≤ P) :
    a * ∫ t in Ioi (0 : ℝ), wt R u t ≤ P / a := by
  have cu := wt_cont R hu
  have base : ∀ T, 0 ≤ T → a * ∫ t in (0 : ℝ)..T, wt R u t ≤ wt R u T + P / a := by
    intro T hT
    have h1 := energy_ge hae hu hg hd hT ha
    have h3 := wt_nonneg R u 0
    have h4 : (∫ t in (0 : ℝ)..T, wt R g t) / a ≤ P / a := by
      have := hP T hT
      gcongr
    have e : 2 * a - a = a := by ring
    rw [e] at h1
    linarith
  have nth : ∀ n : ℕ, a * ∫ t in (0 : ℝ)..n, wt R u t ≤
      ((∫ t in (0 : ℝ)..((n : ℝ) + 1), wt R u t) - ∫ t in (0 : ℝ)..n, wt R u t) + P / a := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : ∫ _t in (n : ℝ)..((n : ℝ) + 1), (a * ∫ s in (0 : ℝ)..n, wt R u s) ≤
        ∫ t in (n : ℝ)..((n : ℝ) + 1), (wt R u t + P / a) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _)
        ((cu.add continuous_const).intervalIntegrable _ _) fun t ht => ?_
      have h2 := iint_mono cu (wt_nonneg R u) hn ht.1
      have h3 := base t (hn.trans ht.1)
      have h4 : a * ∫ s in (0 : ℝ)..n, wt R u s ≤ a * ∫ s in (0 : ℝ)..t, wt R u s := by gcongr
      linarith
    rw [intervalIntegral.integral_add (cu.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const] at h1
    have h2 : (∫ t in (0 : ℝ)..((n : ℝ) + 1), wt R u t) - ∫ t in (0 : ℝ)..n, wt R u t =
        ∫ t in (n : ℝ)..((n : ℝ) + 1), wt R u t :=
      intervalIntegral.integral_interval_sub_left (cu.intervalIntegrable _ _)
        (cu.intervalIntegrable _ _)
    rw [h2]
    simpa using h1
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 iu tendsto_natCast_atTop_atTop
  have t2 := intervalIntegral_tendsto_integral_Ioi (b := fun n : ℕ => (n : ℝ) + 1) 0 iu
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have := le_of_tendsto_of_tendsto' (t1.const_mul a) ((t2.sub t1).add_const (P / a)) nth
  simpa using this
end GlobalTheory.CompanionTheory.LineChainProof
