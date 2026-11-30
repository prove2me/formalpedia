-- Prove2me | solution 1 for hasFDerivAt_logPot_of_C1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:25.553726+00:00
-- url     : https://prove2.me/submissions/2b186436-b485-43e9-b595-c122c6b8e1bc

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_eb.hex_95.Thm_integrableOn_ball_log_norm
public import Theorems.hex_3b.hex_10.Thm_logPot_eq_conv
public import Theorems.hex_60.hex_3e.Thm_clm_eq_re_im

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
theorem _root_.solution (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (w₀ : ℂ) :
    HasFDerivAt (logPot h) (logPot (dirDeriv h 1) w₀ • Complex.reCLM +
      logPot (dirDeriv h Complex.I) w₀ • Complex.imCLM) w₀ := by
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hcd.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  obtain ⟨ρ, hρ⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set R := ‖w₀‖ + 1 + |ρ| + 1
  have hzero : ∀ w ∈ ball w₀ 1, ∀ y : ℂ, R ≤ ‖y‖ → fderiv ℝ h (w - y) = 0 := by
    intro w hw y hy
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have h1 := mem_closedBall_zero_iff.1 (hρ (tsupport_fderiv_subset ℝ hm))
    have h2 : ‖w‖ < ‖w₀‖ + 1 := by
      have := mem_ball_iff_norm.1 hw
      calc ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by
            calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
        _ < _ := by linarith
    have h3 : ‖y‖ ≤ ‖w‖ + ‖w - y‖ := by
      calc ‖y‖ = ‖w - (w - y)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith [le_abs_self ρ]
  have hlogint : IntegrableOn (fun y : ℂ => Real.log ‖y‖) (ball 0 R) := integrableOn_ball_log_norm R
  have hbound_int : Integrable (fun y : ℂ => (ball 0 R).indicator (fun y => |Real.log ‖y‖| * C) y) :=
    (integrable_indicator_iff measurableSet_ball).2 (hlogint.abs.mul_const C)
  have hcont : ∀ w : ℂ, Continuous fun y : ℂ => h (w - y) := fun w =>
    hd.continuous.comp (continuous_const.sub continuous_id)
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (fun y : ℂ => Real.log ‖y‖ * h (w - y)) := fun w =>
    (Real.measurable_log.comp measurable_norm).aestronglyMeasurable.mul
      (hcont w).aestronglyMeasurable
  obtain ⟨Ch, hCh⟩ := hd.continuous.bounded_above_of_compact_support hc
  have hzero' : ∀ y : ℂ, R ≤ ‖y‖ → h (w₀ - y) = 0 := by
    intro y hy
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have h1 := mem_closedBall_zero_iff.1 (hρ hm)
    have h3 : ‖y‖ ≤ ‖w₀‖ + ‖w₀ - y‖ := by
      calc ‖y‖ = ‖w₀ - (w₀ - y)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith [le_abs_self ρ]
  have hint : Integrable (fun y : ℂ => Real.log ‖y‖ * h (w₀ - y)) := by
    refine Integrable.mono' ((integrable_indicator_iff measurableSet_ball).2
      (hlogint.abs.mul_const Ch))
      (hmeas w₀) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCh _) (abs_nonneg _)
    · rw [indicator_of_notMem hy, hzero' y (by simpa using hy)]
      simp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun w y => Real.log ‖y‖ * h (w - y))
    (F' := fun w y => Real.log ‖y‖ • fderiv ℝ h (w - y))
    (bound := fun y => (ball 0 R).indicator (fun y => |Real.log ‖y‖| * C) y)
    (ball_mem_nhds w₀ one_pos) (Eventually.of_forall hmeas) hint ?_ ?_ hbound_int ?_
  · have hL : (∫ y, Real.log ‖y‖ • fderiv ℝ h (w₀ - y)) =
        logPot (dirDeriv h 1) w₀ • Complex.reCLM +
          logPot (dirDeriv h Complex.I) w₀ • Complex.imCLM := by
      have hI : Integrable (fun y : ℂ => Real.log ‖y‖ • fderiv ℝ h (w₀ - y)) := by
        refine Integrable.mono' hbound_int ?_ (Eventually.of_forall fun y => ?_)
        · exact (Real.measurable_log.comp measurable_norm).aestronglyMeasurable.smul
            (hcd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        · by_cases hy : y ∈ ball (0 : ℂ) R
          · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
          · rw [indicator_of_notMem hy, hzero w₀ (mem_ball_self one_pos) y (by simpa using hy)]
            simp
      rw [clm_eq_re_im (∫ y, Real.log ‖y‖ • fderiv ℝ h (w₀ - y)),
        ContinuousLinearMap.integral_apply hI, ContinuousLinearMap.integral_apply hI,
        logPot_eq_conv, logPot_eq_conv]
      rfl
    rw [← hL]
    have e : logPot h = fun x => ∫ y, Real.log ‖y‖ * h (x - y) := funext (logPot_eq_conv h)
    rw [e]
    exact hderiv
  · exact (Real.measurable_log.comp measurable_norm).aestronglyMeasurable.smul
      (hcd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y w hw => ?_
    beta_reduce
    by_cases hy : y ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    · rw [indicator_of_notMem hy, hzero w hw y (by simpa using hy)]
      simp
  · refine Eventually.of_forall fun y w _ => ?_
    have := ((hd (w - y)).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const y)).const_mul
      (Real.log ‖y‖)
    simpa using this
