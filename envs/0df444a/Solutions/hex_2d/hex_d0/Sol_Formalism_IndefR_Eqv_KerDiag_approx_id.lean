-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.approx_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:40:03.299483+00:00
-- url     : https://prove2.me/submissions/87e16882-5ced-403c-ac08-d77ca4a65be3

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Theorems.hex_e0.hex_4f.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_contDiff
import Theorems.hex_39.hex_4c.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_nonneg
import Theorems.hex_50.hex_91.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_pos_one
import Theorems.hex_ff.hex_c2.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_support
import Theorems.hex_ee.hex_b7.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_compact
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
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
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution (ε : Fin n → Bool) (f : PI.UpqRep.UJ ε → ℂ) (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      ‖(∫ h, Φ (PI.UpqRep.umat h) * f h ∂(PI.UpqRep.muG ε)) - f 1‖ ≤ δ := by
  have hemb : Topology.IsClosedEmbedding (PI.UpqRep.umat (ε := ε)) := (PI.UpqRep.isClosedEmbeddingMatrix n ε).1
  have hcont1 : ∀ᶠ h in 𝓝 (1 : PI.UpqRep.UJ ε), ‖f h - f 1‖ < δ := by
    have hev := (hf.tendsto 1).eventually (Metric.ball_mem_nhds (f 1) hδ)
    filter_upwards [hev] with h hh
    rwa [dist_eq_norm] at hh
  rw [hemb.isInducing.nhds_eq_comap, Filter.eventually_comap] at hcont1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hcont1
  have hu1 : PI.UpqRep.umat (1 : PI.UpqRep.UJ ε) = 1 := rfl
  set b : PI.UpqRep.UJ ε → ℝ := fun h => bumpQ r (PI.UpqRep.umat h) with hb_def
  have hb_cont : Continuous b := (bumpQ_contDiff r).continuous.comp hemb.continuous
  have hb_cs : HasCompactSupport b := (bumpQ_compact hr).comp_isClosedEmbedding hemb
  have hb_nn : 0 ≤ b := fun h => bumpQ_nonneg r _
  have hb1 : b 1 ≠ 0 := by
    show bumpQ r (PI.UpqRep.umat (1 : PI.UpqRep.UJ ε)) ≠ 0
    rw [hu1]
    exact bumpQ_pos_one.ne'
  have hI : 0 < ∫ h, b h ∂(PI.UpqRep.muG ε) :=
    hb_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hb_cs hb_nn hb1
  set I := ∫ h, b h ∂(PI.UpqRep.muG ε) with hI_def
  have hint_b : Integrable b (PI.UpqRep.muG ε) := hb_cont.integrable_of_hasCompactSupport hb_cs
  refine ⟨fun m => ((bumpQ r m / I : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp ((bumpQ_contDiff r).div_const I)
  · exact (bumpQ_compact hr).comp_left (g := fun x : ℝ => ((x / I : ℝ) : ℂ)) (by simp)
  · show ‖(∫ h, ((b h / I : ℝ) : ℂ) * f h ∂(PI.UpqRep.muG ε)) - f 1‖ ≤ δ
    have hsum1 : ∫ h, ((b h / I : ℝ) : ℂ) ∂(PI.UpqRep.muG ε) = 1 := by
      rw [integral_complex_ofReal, integral_div, div_self hI.ne']
      simp
    have hi1 : Integrable (fun h => ((b h / I : ℝ) : ℂ) * f h) (PI.UpqRep.muG ε) := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (Complex.continuous_ofReal.comp (hb_cont.div_const I)).mul hf
      · exact (hb_cs.comp_left (g := fun x : ℝ => ((x / I : ℝ) : ℂ)) (by simp)).mul_right
    have hi2 : Integrable (fun h => ((b h / I : ℝ) : ℂ) * f 1) (PI.UpqRep.muG ε) :=
      (hint_b.div_const I).ofReal.mul_const _
    have key : (∫ h, ((b h / I : ℝ) : ℂ) * f h ∂(PI.UpqRep.muG ε)) - f 1
        = ∫ h, ((b h / I : ℝ) : ℂ) * (f h - f 1) ∂(PI.UpqRep.muG ε) := by
      simp_rw [mul_sub]
      rw [integral_sub hi1 hi2, integral_mul_const, hsum1, one_mul]
    rw [key]
    calc ‖∫ h, ((b h / I : ℝ) : ℂ) * (f h - f 1) ∂(PI.UpqRep.muG ε)‖
        ≤ ∫ h, (b h / I) * δ ∂(PI.UpqRep.muG ε) := by
          apply norm_integral_le_of_norm_le ((hint_b.div_const I).mul_const δ)
          refine Filter.Eventually.of_forall fun h => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hb_nn h) hI.le)]
          by_cases hz : b h = 0
          · simp [hz]
          · apply mul_le_mul_of_nonneg_left _ (div_nonneg (hb_nn h) hI.le)
            have hlt := bumpQ_support hr hz
            refine (hball _ ?_ h rfl).le
            rw [Metric.mem_ball, dist_eq_norm, hu1]
            exact hlt
      _ = δ := by rw [integral_mul_const, integral_div, div_self hI.ne', one_mul]
end Formalism.IndefR.Eqv.KerDiag
