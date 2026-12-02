-- Prove2me | solution 1 for GMCPBandit.Regret.glm_score_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:04:53.925283+00:00
-- url     : https://prove2.me/submissions/52b0c8ce-d507-4c82-8b80-b0cbb3c11ffd

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory Filter Topology

namespace GMCPBandit.Regret

theorem measurable_deriv_param' {α : Type*} [MeasurableSpace α] (Φ : α → ℝ → ℝ)
    (hΦ : Measurable (Function.uncurry Φ)) (hd : ∀ a, Differentiable ℝ (Φ a)) :
    Measurable (fun p : α × ℝ => deriv (Φ p.1) p.2) := by
  set q : ℕ → α × ℝ → ℝ := fun k p => ((k : ℝ) + 1) * (Φ p.1 (p.2 + 1 / ((k : ℝ) + 1)) - Φ p.1 p.2)
  have hq : ∀ k, Measurable (q k) := by
    intro k
    have h1 : Measurable (fun p : α × ℝ => Φ p.1 (p.2 + 1 / ((k : ℝ) + 1))) :=
      hΦ.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    have h2 : Measurable (fun p : α × ℝ => Φ p.1 p.2) := hΦ.comp (measurable_fst.prodMk measurable_snd)
    exact (h1.sub h2).const_mul _
  refine measurable_of_tendsto_metrizable hq ?_
  rw [tendsto_pi_nhds]
  intro p
  have hs := ((hd p.1) p.2).hasDerivAt.tendsto_slope_zero_right
  have hseq : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall (fun k => Set.mem_Ioi.mpr (by positivity))
  have := hs.comp hseq
  refine this.congr (fun k => ?_)
  simp only [Function.comp_apply, q, smul_eq_mul, one_div, inv_inv]

/-- measurability of `(r, η) ↦ f'(r | η)` -/
lemma glm_measurable_negLogDens_deriv (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η)) :
    Measurable (fun p : ℝ × ℝ =>
      deriv (fun η => if p.1 ∈ Set.Icc (-Rmax) Rmax then negLogDens g p.1 η else 0) p.2) := by
  classical
  refine measurable_deriv_param' (fun r η => if r ∈ Set.Icc (-Rmax) Rmax then negLogDens g r η else 0)
    ?_ ?_
  · have hm : Measurable (fun p : ℝ × ℝ => negLogDens g p.1 p.2) := by
      unfold negLogDens
      exact (Real.measurable_log.comp hglm.measurable_g).neg
    refine Measurable.ite (measurableSet_Icc.preimage measurable_fst) hm measurable_const
  · intro r
    by_cases hr : r ∈ Set.Icc (-Rmax) Rmax
    · simpa [hr] using hF r hr
    · simp [hr]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ) (hB : 0 < B)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ) :
    ∀ η : ℝ, |η| ≤ B → ∫ r, deriv (fun η => negLogDens g r η) η * g r η ∂ν = 0 := by
  classical
  set I := Set.Icc (-Rmax) Rmax with hI
  have hae : ∀ᵐ r ∂ν, r ∈ I := by
    rw [ae_iff]; exact hglm.concentrated
  set F : ℝ → ℝ → ℝ := fun r η => negLogDens g r η with hFdef
  have hgexp : ∀ r ∈ I, ∀ η, g r η = Real.exp (-F r η) := by
    intro r hr η
    simp only [F, negLogDens, neg_neg]
    rw [Real.exp_log (hglm.pos r hr η)]
  have hdiff : ∀ r ∈ I, Differentiable ℝ (F r) := fun r hr =>
    (hF r hr).1.differentiable (by simp)
  have hcontd : ∀ r ∈ I, Continuous (deriv (F r)) := fun r hr =>
    (hF r hr).1.continuous_deriv (by simp)
  have hσ : 0 ≤ σ ∨ ¬ ∃ r, r ∈ I := by
    by_cases h : ∃ r, r ∈ I
    · obtain ⟨r, hr⟩ := h
      left; exact le_trans (abs_nonneg _) ((hF r hr).2 0 (by simp [hB.le]))
    · right; exact h
  -- Lipschitz bound and domination
  have hlip : ∀ r ∈ I, ∀ η, |η| ≤ B → g r η ≤ g r 0 * Real.exp (σ * B) := by
    intro r hr η hη
    have hs : Convex ℝ (Set.Icc (-B) B) := convex_Icc _ _
    have hmem : ∀ x, |x| ≤ B → x ∈ Set.Icc (-B) B := fun x hx => abs_le.mp hx
    have h := hs.norm_image_sub_le_of_norm_deriv_le (f := F r) (C := σ)
      (fun x _ => (hdiff r hr) x) (fun x hx => by
        simpa [Real.norm_eq_abs] using (hF r hr).2 x (abs_le.mpr hx))
      (hmem 0 (by simp [hB.le])) (hmem η hη)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
    rw [hgexp r hr η, hgexp r hr 0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hσ0 : 0 ≤ σ := le_trans (abs_nonneg _) ((hF r hr).2 0 (by simp [hB.le]))
    have : |η| * σ ≤ B * σ := mul_le_mul_of_nonneg_right hη hσ0
    have := neg_abs_le (F r η - F r 0)
    nlinarith [abs_nonneg η]
  set bound : ℝ → ℝ := fun r => σ * Real.exp (σ * B) * g r 0 with hbound
  have hbint : Integrable bound ν := (hglm.integrable 0).const_mul _
  -- measurability of the derivative integrand
  set F' : ℝ → ℝ → ℝ := fun η r => deriv (F r) η * g r η with hF'def
  have hF'meas : ∀ η, AEStronglyMeasurable (F' η) ν := by
    intro η
    have hm := glm_measurable_negLogDens_deriv ν g Rmax hglm (fun r hr => hdiff r hr)
    have hm2 : Measurable (fun r => deriv (fun η => if r ∈ I then negLogDens g r η else 0) η) :=
      hm.comp (measurable_id.prodMk measurable_const)
    have hgm : Measurable (fun r => g r η) := hglm.measurable_g.comp (measurable_id.prodMk measurable_const)
    refine (hm2.mul hgm).aestronglyMeasurable.congr ?_
    filter_upwards [hae] with r hr
    simp [F', F, hr]
  have hF'bound : ∀ η, |η| ≤ B → ∀ᵐ r ∂ν, ‖F' η r‖ ≤ bound r := by
    intro η hη
    filter_upwards [hae] with r hr
    simp only [F', bound, Real.norm_eq_abs, abs_mul]
    have h1 := (hF r hr).2 η hη
    have h2 : |g r η| = g r η := abs_of_pos (hglm.pos r hr η)
    rw [h2]
    have h3 := hlip r hr η hη
    have hg0 : 0 ≤ g r η := (hglm.pos r hr η).le
    have hσ0 : 0 ≤ σ := le_trans (abs_nonneg _) h1
    calc |deriv (F r) η| * g r η ≤ σ * g r η := mul_le_mul_of_nonneg_right h1 hg0
      _ ≤ σ * (g r 0 * Real.exp (σ * B)) := mul_le_mul_of_nonneg_left h3 hσ0
      _ = σ * Real.exp (σ * B) * g r 0 := by ring
  -- interior: derivative of the normalizing integral
  have hint : ∀ η0, |η0| < B → ∫ r, F' η0 r ∂ν = 0 := by
    intro η0 hη0
    set ε := B - |η0| with hε
    have hεpos : 0 < ε := by linarith
    have hball : ∀ η ∈ Metric.ball η0 ε, |η| ≤ B := by
      intro η hη
      rw [Metric.mem_ball, Real.dist_eq] at hη
      have := abs_sub_abs_le_abs_sub η η0
      linarith
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
      (F := fun η r => g r η) (F' := fun η r => -F' η r) (x₀ := η0) (bound := bound)
      (Metric.ball_mem_nhds η0 hεpos)
      (Eventually.of_forall (fun η => (hglm.measurable_g.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable))
      (hglm.integrable η0) (hF'meas η0).neg
      (by
        have : ∀ η ∈ Metric.ball η0 ε, ∀ᵐ r ∂ν, ‖-F' η r‖ ≤ bound r := fun η hη => by
          simpa [norm_neg] using hF'bound η (hball η hη)
        -- need uniform a.e. statement
        filter_upwards [hae] with r hr
        intro η hη
        simp only [norm_neg, F', bound, Real.norm_eq_abs, abs_mul]
        have h1 := (hF r hr).2 η (hball η hη)
        rw [abs_of_pos (hglm.pos r hr η)]
        have h3 := hlip r hr η (hball η hη)
        have hg0 : 0 ≤ g r η := (hglm.pos r hr η).le
        have hσ0 : 0 ≤ σ := le_trans (abs_nonneg _) h1
        calc |deriv (F r) η| * g r η ≤ σ * g r η := mul_le_mul_of_nonneg_right h1 hg0
          _ ≤ σ * (g r 0 * Real.exp (σ * B)) := mul_le_mul_of_nonneg_left h3 hσ0
          _ = σ * Real.exp (σ * B) * g r 0 := by ring)
      hbint
      (by
        filter_upwards [hae] with r hr
        intro η _
        have hfun : (fun η => g r η) = fun η => Real.exp (-F r η) := funext (hgexp r hr)
        show HasDerivAt (fun η => g r η) (-F' η r) η
        rw [hfun]
        have h1 : HasDerivAt (fun η => Real.exp (-F r η)) (Real.exp (-F r η) * -deriv (F r) η) η :=
          ((hdiff r hr) η).hasDerivAt.neg.exp
        exact h1.congr_deriv (by rw [← hgexp r hr η]; simp only [F']; ring))
    have hconst : (fun η => ∫ r, g r η ∂ν) = fun _ => (1 : ℝ) := funext hglm.normalized
    have h2 := hd.2
    rw [hconst] at h2
    have h3 := h2.unique (hasDerivAt_const η0 (1 : ℝ))
    rw [integral_neg] at h3
    linarith
  -- continuity on the closed interval
  have hcont : ContinuousOn (fun η => ∫ r, F' η r ∂ν) (Set.Icc (-B) B) := by
    refine continuousOn_of_dominated (bound := bound) (fun η _ => hF'meas η)
      (fun η hη => hF'bound η (abs_le.mpr hη)) hbint ?_
    filter_upwards [hae] with r hr
    refine Continuous.continuousOn ?_
    have hg : Continuous (fun η => g r η) := by
      have : (fun η => g r η) = fun η => Real.exp (-F r η) := funext (hgexp r hr)
      rw [this]; exact ((hdiff r hr).continuous.neg).rexp
    exact (hcontd r hr).mul hg
  intro η hη
  have heq : Set.EqOn (fun η => ∫ r, F' η r ∂ν) (fun _ => (0 : ℝ)) (Set.Icc (-B) B) := by
    refine Set.EqOn.of_subset_closure (s := Set.Ioo (-B) B) ?_ hcont continuousOn_const
      Set.Ioo_subset_Icc_self ?_
    · intro x hx; exact hint x (abs_lt.mpr hx)
    · rw [closure_Ioo (by linarith)]
  exact heq (abs_le.mp hη)
