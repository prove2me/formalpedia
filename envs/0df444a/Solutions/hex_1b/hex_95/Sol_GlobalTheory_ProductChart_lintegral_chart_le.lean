-- Prove2me | solution 1 for GlobalTheory.ProductChart.lintegral_chart_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:26:58.540221+00:00
-- url     : https://prove2.me/submissions/de7355f1-91e2-4e54-8c65-4049247651e5

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Theorems.hex_9f.hex_c9.Thm_GlobalTheory_ProductChart_lintegral_le_of_balls
import Theorems.hex_27.hex_6a.Thm_GlobalTheory_ProductChart_eventually_ball_subset
import Theorems.hex_b2.hex_45.Thm_GlobalTheory_ProductChart_continuous_chart
import Theorems.hex_49.hex_22.Thm_GlobalTheory_ProductChart_exists_ratio
import Theorems.hex_6b.hex_82.Thm_GlobalTheory_ProductChart_one_le_exp_mul_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7b.hex_32.Thm_GlobalTheory_ExpChartExpanding_expanding
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_NearUnitaryExp_sqrt_hs_eq_norm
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open Metric Filter Topology
open scoped ENNReal Matrix.Norms.Frobenius
namespace GlobalTheory.ProductChart
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (c s : ℝ) (E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ) (Θ : (Fin (n ^ 2) → ℝ) → UJ ε), IsGauge ε c → (∀ i, inG ε (E i)) → (∀ i j, ((E i * (E j)ᴴ).trace).re = if i = j then 1 else 0) → 0 < s → n * (Real.exp (3 * n ^ 2 * s) - 1) ≤ 1 / 2 → (∀ t, uMat (Θ t) = (List.ofFn fun i => NormedSpace.exp ((t i : ℂ) • E i)).prod) → ∀ Φ : UJ ε → ENNReal, Measurable Φ → ∫⁻ t in Set.pi Set.univ (fun _ : Fin (n ^ 2) => Set.Icc (0 : ℝ) s), Φ (Θ t) ≤ ENNReal.ofReal (Real.exp (2 * n ^ 3 * (Real.exp (2 * n ^ 2 * s) - 1)) * c) * ∫⁻ y in Θ '' Set.pi Set.univ (fun _ : Fin (n ^ 2) => Set.Icc (0 : ℝ) s), Φ y ∂(muG ε) := by
  intro n ε c s E Θ hc hG hE hs hn hΘ Φ hΦ
  set K := Real.exp (2 * n ^ 3 * (Real.exp (2 * n ^ 2 * s) - 1)) with hK
  set δ : ℝ := n * (Real.exp (2 * n ^ 2 * s) - 1) with hδ
  have he0 : 0 ≤ Real.exp (2 * n ^ 2 * s) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    refine le_trans ?_ hn
    rw [hδ]; gcongr; norm_num
  have hK1 : 1 ≤ K * (1 - δ) ^ (n ^ 2) := by
    convert one_le_exp_mul_pow (N := n ^ 2) hδ0 hδ1 using 3
    rw [hδ]; push_cast; ring
  let Θ' : EuclideanSpace ℝ (Fin (n ^ 2)) → UJ ε := fun y => Θ y.ofLp
  have hΘ' : ∀ y, uMat (Θ' y) = (List.ofFn fun i => NormedSpace.exp (y i • E i)).prod := by
    intro y
    simp only [Θ', hΘ, Complex.coe_smul]
  set Q := Set.pi Set.univ (fun _ : Fin (n ^ 2) => Set.Icc (0 : ℝ) s) with hQ
  set Q₀ := Set.pi Set.univ (fun _ : Fin (n ^ 2) => Set.Ioo (0 : ℝ) s) with hQ₀
  have hQQ : Q₀ ⊆ Q := Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
  have hQo : IsOpen Q₀ := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  let U : Set (EuclideanSpace ℝ (Fin (n ^ 2))) := WithLp.ofLp ⁻¹' Q₀
  have hU : IsOpen U := hQo.preimage (PiLp.continuous_ofLp 2 _)
  have hinj : Set.InjOn Θ' U := by
    intro x hx y hy hxy
    have h1 := GlobalTheory.ExpChartExpanding.expanding n E s hs.le hE x.ofLp y.ofLp
      fun i => ⟨hQQ hx i trivial, hQQ hy i trivial⟩
    rw [← hΘ, ← hΘ, show Θ x.ofLp = Θ y.ofLp from hxy, sub_self,
      NearUnitaryExp.sqrt_hs_eq_norm, norm_zero] at h1
    have h2 : ‖x - y‖ = Real.sqrt (∑ i, (x.ofLp i - y.ofLp i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]; simp
    rw [← h2] at h1
    have : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have main := lintegral_le_of_balls (muG ε) Θ' U (ENNReal.ofReal (K * c)) ENNReal.ofReal_ne_top hU
    (continuous_chart Θ' hΘ') hinj ?_ Φ hΦ
  · have hae : Q =ᵐ[volume] Q₀ := Measure.pi_Ioo_ae_eq_pi_Icc.symm
    have hmp := (PiLp.volume_preserving_ofLp (Fin (n ^ 2))).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin (n ^ 2) → ℝ)).symm.measurableEmbedding (fun t => Φ (Θ t)) Q₀
    rw [setLIntegral_congr hae, ← hmp]
    refine main.trans ?_
    gcongr
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.ofLp, hQQ hx, rfl⟩
  intro t ht a ha
  have ha' : a.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal ha.ne_top ENNReal.one_ne_top).2 ha
  obtain ⟨lam, hl0, hl1, hl2⟩ := exists_ratio ha' hK1 (by linarith)
  have e1 := eventually_ball_subset hG hE hs.le Θ' hΘ' t
    (fun i => by have := ht i trivial; rw [abs_of_pos this.1]; exact this.2.le) hl1
  set ω := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n ^ 2))) 1)) with hω
  have hω1 : ω ≠ ⊤ := measure_ball_lt_top.ne
  have hω0 : 0 < ω.toReal := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' hω1
  have hT : Tendsto (fun r : ℝ => lam * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => lam * r) (𝓝 0) (𝓝 (lam * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hl0 hr
  have e2 := ((Tendsto.comp hc hT).const_mul (K * lam ^ (n ^ 2))).eventually
    (lt_mem_nhds (mul_lt_mul_of_pos_right hl2 hω0))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with r hr1 hr2 hr3
  have hr : 0 < r := hr3
  set T := {g : UJ ε | Real.sqrt (Formalism.REAL.hs (uMat g - 1)) ≤ lam * r} with hT
  have h1 : muG ε T ≤ muG ε (Θ' '' closedBall t r) := by
    rw [← measure_preimage_mul (muG ε) (Θ' t) (Θ' '' closedBall t r)]
    refine measure_mono fun g hg => hr1 g ?_
    rw [← NearUnitaryExp.sqrt_hs_eq_norm]; exact hg
  have h2 : a.toReal * (r ^ (n ^ 2) * ω.toReal) ≤ K * c * (muG ε T).toReal := by
    change a.toReal * ω.toReal < K * lam ^ (n ^ 2) * (c * (muG ε T).toReal / (lam * r) ^ (n ^ 2)) at hr2
    have h3 : K * lam ^ (n ^ 2) * (c * (muG ε T).toReal / (lam * r) ^ (n ^ 2)) =
        K * c * (muG ε T).toReal / r ^ (n ^ 2) := by
      rw [mul_pow]; field_simp
    rw [h3, lt_div_iff₀ (by positivity)] at hr2
    linarith
  rw [Measure.addHaar_closedBall _ _ hr.le, finrank_euclideanSpace_fin, ← hω]
  calc a * (ENNReal.ofReal (r ^ (n ^ 2)) * ω)
      = ENNReal.ofReal (a.toReal * (r ^ (n ^ 2) * ω.toReal)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal ha.ne_top, ENNReal.ofReal_toReal hω1]
    _ ≤ ENNReal.ofReal (K * c * (muG ε T).toReal) := ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (K * c) * ENNReal.ofReal (muG ε T).toReal :=
        ENNReal.ofReal_mul' ENNReal.toReal_nonneg
    _ ≤ _ := by gcongr; exact ENNReal.ofReal_toReal_le.trans h1
end GlobalTheory.ProductChart
