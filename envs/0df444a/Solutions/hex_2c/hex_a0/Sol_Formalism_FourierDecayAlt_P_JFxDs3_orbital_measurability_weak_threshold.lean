-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JFxDs3.orbital_measurability_weak_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T20:24:33.671737+00:00
-- url     : https://prove2.me/submissions/f24672ab-9093-4ad5-91b4-04cdc3d161b0

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_da.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDomainMeasurable
import Definitions.hex_af.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothWordsAll
import Definitions.hex_d5.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichRhoAction
import Definitions.hex_95.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordIntegralScaling
import Definitions.hex_52.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalMeasurabilityWeakThreshold
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_06.hex_af.Thm_Formalism_FourierDecayAlt_P_B4_cc_nonneg
import Theorems.hex_67.hex_a0.Thm_Formalism_FourierDecayAlt_P_B4_ckOn_mono
import Theorems.hex_db.hex_59.Thm_Formalism_FourierDecayAlt_P_B4_dLR_eq
import Theorems.hex_ce.hex_ac.Thm_Formalism_FourierDecayAlt_P_B4_length_lr
import Theorems.hex_8c.hex_03.Thm_Formalism_FourierDecayAlt_P_B4_lrt_lr
import Theorems.hex_60.hex_f0.Thm_Formalism_FourierDecayAlt_P_B4_smooth_on_of_word_derivatives
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_ab.hex_04.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_mono
import Theorems.hex_8a.hex_0d.Thm_Formalism_FourierDecayAlt_P_B6_Sd_continuousOn
import Theorems.hex_70.hex_2a.Thm_Formalism_FourierDecayAlt_P_B6_ae_inSS
import Theorems.hex_da.hex_33.Thm_Formalism_FourierDecayAlt_P_B6_conjugated_pair_continuous_on
import Theorems.hex_96.hex_b1.Thm_Formalism_FourierDecayAlt_P_B6_continuousOn_of_contDiffOn_group
import Theorems.hex_44.hex_61.Thm_Formalism_FourierDecayAlt_P_B6_measurableSet_inSS
import Theorems.hex_97.hex_9e.Thm_Formalism_FourierDecayAlt_P_B6_rho_eq
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_1c.hex_52.Thm_Formalism_FourierDecayAlt_P_B7_sgs_mem
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_71.hex_53.Thm_Formalism_FourierDecayAlt_P_JFxDs3_adM_cont
import Theorems.hex_3a.hex_1a.Thm_Formalism_FourierDecayAlt_P_JFxDs3_adM_lie
import Theorems.hex_a3.hex_3b.Thm_Formalism_FourierDecayAlt_P_JFxDs3_cont_sum
import Theorems.hex_42.hex_11.Thm_Formalism_FourierDecayAlt_P_JFxDs3_le_sum_map
import Theorems.hex_1a.hex_87.Thm_Formalism_FourierDecayAlt_P_JFxDs3_lr_ad
import Theorems.hex_95.hex_e1.Thm_Formalism_FourierDecayAlt_P_JFxDs3_tele
import Theorems.hex_98.hex_af.Thm_Formalism_FourierDecayAlt_P_SandwichRhoAction_rho_eq
import Theorems.hex_f3.hex_38.Thm_Formalism_FourierDecayAlt_P_Ux8_cc_nonneg
import Theorems.hex_06.hex_bb.Thm_P2M_Formalism_FourierDecayAlt_P_JFxDs3_unit_lr__0fb147390fef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JFxDs3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.JFxDs3
theorem _root_.solution : Formalism.FourierDecayAlt.P.WeakThresholdClauses.JDomMeasW := by
  intro k r Wp Wq _ _ _ _ _ _ D A m F hThr hF u v hu hv hl g hg
  obtain ⟨c, hc⟩ := hF
  have hc0 : 0 ≤ c := cc_nonneg hc
  have hgG : g ∈ GV k r := hg.1
  have hA : 0 ≤ A := by
    have h1 := hThr.1
    have h2 : (0 : ℝ) ≤ 6 * (r : ℝ) * (m : ℝ) := by positivity
    linarith
  have hwu : ∀ x ∈ lr u v, unitLie k r x.2 := unit_lr' hu hv
  have hwt : LRt ((lr u v).map Prod.fst) := lrt_lr u v
  have hwl : (lr u v).length ≤ m := by rw [length_lr]; exact hl
  have hx : ContinuousOn (fun p => sgs p g) {p : SS k r | D.inSS p} := B6.conjugated_pair_continuous_on D g
  have hxG : ∀ p ∈ {p : SS k r | D.inSS p}, sgs p g ∈ GV k r := fun p hp => B7.sgs_mem D hp hgG
  have hmain : ContinuousOn (fun p => W ((lr u v).map (adM p)) F (sgs p g)) {p : SS k r | D.inSS p} := by
    intro p₀ hp₀
    have hAL : AllLie ((lr u v).map (adM p₀)) := by
      intro y hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      exact adM_lie hp₀ (hwu y' hy').1
    have hck : CkOn ((0 : ℕ) : ℕ∞) (GV k r) (W ((lr u v).map (adM p₀)) F) :=
      smooth_on_of_word_derivatives ((lr u v).map (adM p₀)) hAL 0 (ckOn_mono (by simpa using hwl) hc.1)
    have hsec : ContinuousWithinAt (fun p => W ((lr u v).map (adM p₀)) F (sgs p g)) {p : SS k r | D.inSS p} p₀ :=
      ((B6.continuousOn_of_contDiffOn_group hck).comp hx hxG) p₀ hp₀
    let Kf : SS k r → ℝ := fun p => 1 + ((lr u v).map fun x => ‖(adM p x).2‖ + ‖(adM p₀ x).2‖).sum
    let εf : SS k r → ℝ := fun p => ((lr u v).map fun x => ‖(adM p x).2 - (adM p₀ x).2‖).sum
    have hKc : ContinuousOn Kf {p : SS k r | D.inSS p} :=
      continuousOn_const.add (cont_sum _ (fun x p => ‖(adM p x).2‖ + ‖(adM p₀ x).2‖) (lr u v)
        (fun x _ => (adM_cont D x).norm.add continuousOn_const))
    have hεc : ContinuousOn εf {p : SS k r | D.inSS p} :=
      cont_sum _ (fun x p => ‖(adM p x).2 - (adM p₀ x).2‖) (lr u v)
        (fun x _ => ((adM_cont D x).sub continuousOn_const).norm)
    have hε0 : εf p₀ = 0 := by simp [εf]
    let Bf : SS k r → ℝ := fun p => ((lr u v).length : ℝ) * (Kf p ^ m * εf p * c)
    have hBc : ContinuousWithinAt Bf {p : SS k r | D.inSS p} p₀ :=
      continuousWithinAt_const.mul ((((hKc p₀ hp₀).pow m).mul (hεc p₀ hp₀)).mul continuousWithinAt_const)
    have hB0 : Bf p₀ = 0 := by simp [Bf, hε0]
    have hd : Tendsto (fun p => W ((lr u v).map (adM p)) F (sgs p g) - W ((lr u v).map (adM p₀)) F (sgs p g))
        (𝓝[{p : SS k r | D.inSS p}] p₀) (𝓝 0) := by
      have hBt : Tendsto Bf (𝓝[{p : SS k r | D.inSS p}] p₀) (𝓝 0) := by
        have := hBc.tendsto; rwa [hB0] at this
      refine squeeze_zero_norm' ?_ hBt
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hxp := hxG p hp
      have hK1 : 1 ≤ Kf p := le_add_of_nonneg_right (List.sum_nonneg (by
        intro y hy
        obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
        positivity))
      have hT := tele hc hc0 hK1 (adM p) (adM p₀) (lr u v) [] (by simp)
        (by
          intro x hx
          have hmK := le_sum_map (fun x => ‖(adM p x).2‖ + ‖(adM p₀ x).2‖) (fun _ => by positivity) (lr u v) hx
          have hmε := le_sum_map (fun x => ‖(adM p x).2 - (adM p₀ x).2‖) (fun _ => norm_nonneg _) (lr u v) hx
          refine ⟨rfl, rfl, adM_lie hp (hwu x hx).1, adM_lie hp₀ (hwu x hx).1, ?_, ?_, hmε⟩
          · have := norm_nonneg (adM p₀ x).2
            show ‖(adM p x).2‖ ≤ Kf p
            simp only [Kf]; linarith
          · have := norm_nonneg (adM p x).2
            show ‖(adM p₀ x).2‖ ≤ Kf p
            simp only [Kf]; linarith)
        (by simpa using hwt) (by simpa using hwl) _ hxp
      simp only [List.nil_append] at hT
      have h1 : 1 ≤ gN (sgs p g) ^ A := Real.one_le_rpow (BetaSesquilinearity.gN_ge_one hxp) hA
      calc ‖W ((lr u v).map (adM p)) F (sgs p g) - W ((lr u v).map (adM p₀)) F (sgs p g)‖
          ≤ gN (sgs p g) ^ A * ‖W ((lr u v).map (adM p)) F (sgs p g) - W ((lr u v).map (adM p₀)) F (sgs p g)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) h1
        _ ≤ Bf p := hT
    have hdc : ContinuousWithinAt
        (fun p => W ((lr u v).map (adM p)) F (sgs p g) - W ((lr u v).map (adM p₀)) F (sgs p g))
        {p : SS k r | D.inSS p} p₀ := by
      have e0 : (fun p => W ((lr u v).map (adM p)) F (sgs p g) - W ((lr u v).map (adM p₀)) F (sgs p g)) p₀ = 0 :=
        sub_self _
      unfold ContinuousWithinAt
      rw [e0]
      exact hd
    refine (hdc.add hsec).congr (fun p _ => ?_) ?_
    · simp
    · simp
  have hΦ : ContinuousOn (fun p => rho D p (dLR (u.map (AdL p)) (v.map (AdR p)) F) g) {p : SS k r | D.inSS p} := by
    have e : (fun p => rho D p (dLR (u.map (AdL p)) (v.map (AdR p)) F) g) =
        fun p => B6.Sd D p (W ((lr u v).map (adM p)) F (sgs p g)) := by
      funext p
      rw [B6.rho_eq, dLR_eq, lr_ad]
    rw [e]
    exact (B6.Sd_continuousOn D).clm_apply hmain
  have := hΦ.aestronglyMeasurable (μ := D.μSS) (B6.measurableSet_inSS D)
  have hr : D.μSS.restrict {p | D.inSS p} = D.μSS := Measure.restrict_eq_self_of_ae_mem (B5.ae_inSS D)
  rwa [hr] at this
end Formalism.FourierDecayAlt.P.JFxDs3
