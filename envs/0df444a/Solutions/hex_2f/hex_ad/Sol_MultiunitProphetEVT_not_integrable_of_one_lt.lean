-- Prove2me | solution 1 for MultiunitProphetEVT.not_integrable_of_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:26:14.76796+00:00
-- url     : https://prove2.me/submissions/0b1c9d13-f26f-4baf-a594-36a5f93cd77d

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_bf.hex_18.Thm_MultiunitProphetEVT_frechet_quantile_regVar

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma real_Iio_eq_leftLim (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iio x) = Function.leftLim (cdf μ) x := by
  have hnn : 0 ≤ Function.leftLim (cdf μ) x :=
    le_trans (cdf_nonneg μ (x - 1)) ((cdf μ).mono.le_leftLim (by linarith))
  rw [Measure.real]
  conv_lhs => rw [← measure_cdf μ]
  rw [(cdf μ).measure_Iio (tendsto_cdf_atBot μ), sub_zero, ENNReal.toReal_ofReal hnn]

/-- `P(X ≥ U(t)) ≥ 1/t` for `t > 1`. -/
private lemma tail_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 1 < t) :
    1 / t ≤ μ.real (Ici (U μ t)) := by
  have ht0 : 0 < t := by linarith
  set p := 1 - 1 / t with hp
  have hp0 : 0 < p := by rw [hp, sub_pos, div_lt_one ht0]; exact ht
  -- for v < U t, F v < p
  have hlt : ∀ v, v < U μ t → cdf μ v < p := by
    intro v hv
    by_contra hc
    push Not at hc
    -- p ≤ F v ⇒ U t ≤ v
    have hbdd : BddBelow {w : ℝ | p ≤ cdf μ w} := by
      obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
      refine ⟨w, fun s hs => ?_⟩
      by_contra h
      push Not at h
      have := (cdf μ).mono h.le
      simp only [mem_ofPred_eq] at hs
      linarith
    have : U μ t ≤ v := csInf_le hbdd hc
    linarith
  -- μ (Iio (U t)) ≤ p
  have hIio : μ.real (Iio (U μ t)) ≤ p := by
    have hlim : Tendsto (fun v => cdf μ v) (nhdsWithin (U μ t) (Iio (U μ t)))
        (nhds (μ.real (Iio (U μ t)))) := by
      rw [real_Iio_eq_leftLim]; exact (cdf μ).mono.tendsto_leftLim (U μ t)
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun v hv => (hlt v hv).le)
  have hsum : μ.real (Iio (U μ t)) + μ.real (Ici (U μ t)) = 1 := by
    rw [← measureReal_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici, Iio_union_Ici,
      probReal_univ]
  linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : 1 < γ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ¬ Integrable (fun x : ℝ => x) μ := by
  intro hint
  obtain ⟨hU, hrv⟩ := frechet_quantile_regVar μ γ (by linarith) hD
  -- X ≥ 0 a.s.
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ => x := by
    rw [EventuallyLE, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hμ
    simp only [Pi.zero_apply, not_le, mem_setOf_eq] at hx
    exact hx
  -- E X ≥ U(t)/t for t > 1 with U t ≥ 0
  have hbound : ∀ t : ℝ, 1 < t → 0 ≤ U μ t → U μ t / t ≤ ∫ x, x ∂μ := by
    intro t ht hUt
    have h1 : U μ t * μ.real (Ici (U μ t)) ≤ ∫ x in Ici (U μ t), x ∂μ := by
      have := setIntegral_ge_of_const_le (s := Ici (U μ t)) (c := U μ t) (f := fun x : ℝ => x)
        measurableSet_Ici (measure_ne_top _ _) (fun x hx => hx) hint.integrableOn
      rw [smul_eq_mul, mul_comm] at this; exact this
    have h2 : ∫ x in Ici (U μ t), x ∂μ ≤ ∫ x, x ∂μ := setIntegral_le_integral hint hnn
    have h3 := tail_ge μ ht
    have : U μ t / t ≤ U μ t * μ.real (Ici (U μ t)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h3 hUt
    linarith
  -- U(2t) ≥ ρ U(t) with ρ > 2
  set ρ : ℝ := (2 + (2 : ℝ) ^ γ) / 2 with hρ
  have h2γ : (2 : ℝ) < 2 ^ γ := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < 2 ^ γ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hγ
  have hρ2 : 2 < ρ := by rw [hρ]; linarith
  have hev := (hrv 2 two_pos).eventually (lt_mem_nhds (show ρ < 2 ^ γ by rw [hρ]; linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hev.and (hU.eventually (eventually_gt_atTop 0))))
  set t0 := max T 2 with ht0
  have ht02 : 2 ≤ t0 := le_max_right _ _
  have hgrow0 : ∀ m : ℕ, ρ ^ m * U μ t0 ≤ U μ (2 ^ m * t0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hge : T ≤ 2 ^ m * t0 := by
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        nlinarith [le_max_left T 2]
      obtain ⟨h1, h2⟩ := hT _ hge
      rw [lt_div_iff₀ h2] at h1
      rw [pow_succ, pow_succ, show 2 ^ m * 2 * t0 = 2 * (2 ^ m * t0) by ring]
      have : 0 ≤ ρ := by linarith
      nlinarith
  have hgrow : ∀ m : ℕ, (ρ / 2) ^ m * (U μ t0 / t0) ≤ U μ (2 ^ m * t0) / (2 ^ m * t0) := by
    intro m
    have hpos : (0 : ℝ) < 2 ^ m * t0 := by positivity
    rw [div_pow, le_div_iff₀ hpos]
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have : ρ ^ m / 2 ^ m * (U μ t0 / t0) * (2 ^ m * t0) = ρ ^ m * U μ t0 := by
      field_simp
    rw [this]; exact hgrow0 m
  have hU0 : 0 < U μ t0 / t0 := div_pos (hT t0 (le_max_left _ _)).2 (by linarith)
  have hdiv : Tendsto (fun m : ℕ => (ρ / 2) ^ m * (U μ t0 / t0)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const hU0
  obtain ⟨m, hm⟩ := (hdiv.eventually (eventually_gt_atTop (∫ x, x ∂μ))).exists
  have hge : T ≤ 2 ^ m * t0 := by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith [le_max_left T 2]
  have h1 : 1 < 2 ^ m * t0 := by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have := hbound _ h1 (hT _ hge).2.le
  have := hgrow m
  linarith
