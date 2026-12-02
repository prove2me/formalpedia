-- Prove2me | solution 1 for GMCPBandit.Regret.glm_mean_sq_le_kl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:09:23.159052+00:00
-- url     : https://prove2.me/submissions/5bb9a14f-7c0d-4f2e-a973-d2575ab733cd

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma kl_amgm_opt (x A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ A * ε + B / ε) : x ^ 2 ≤ 4 * A * B ∨ x ≤ 0 := by
  by_cases hx : x ≤ 0
  · right; exact hx
  push Not at hx
  left
  by_contra hlt
  push Not at hlt
  by_cases hA0 : A = 0
  · subst hA0
    by_cases hB0 : B = 0
    · subst hB0
      have := h 1 one_pos; simp at this; linarith
    · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have := h (2 * B / x) (by positivity)
      rw [zero_mul, zero_add, div_div_eq_mul_div] at this
      have : B * x / (2 * B) = x / 2 := by field_simp
      linarith
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have := h (x / (2 * A)) (by positivity)
    have e1 : A * (x / (2 * A)) = x / 2 := by field_simp
    have e2 : B / (x / (2 * A)) = 2 * A * B / x := by field_simp
    rw [e1, e2] at this
    have : 2 * A * B / x < x / 2 := by
      rw [div_lt_iff₀ hx]; nlinarith
    linarith

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (η η' : ℝ) (hη : |η| ≤ B) (hη' : |η'| ≤ B) :
    (meanFn ν g η - meanFn ν g η') ^ 2 ≤
      4 * Rmax ^ 2 * ∫ r, (negLogDens g r η' - negLogDens g r η) * g r η ∂ν := by
  classical
  set I := Set.Icc (-Rmax) Rmax with hI
  have hae : ∀ᵐ r ∂ν, r ∈ I := by rw [ae_iff]; exact hglm.concentrated
  have hR := hglm.Rmax_pos
  have hgm : ∀ e : ℝ, Measurable (fun r => g r e) := fun e =>
    hglm.measurable_g.comp (measurable_id.prodMk measurable_const)
  set a : ℝ → ℝ := fun r => Real.sqrt (g r η) with ha
  set a' : ℝ → ℝ := fun r => Real.sqrt (g r η') with ha'
  have ham : Measurable a := (hgm η).sqrt
  have ham' : Measurable a' := (hgm η').sqrt
  have hga : ∀ r ∈ I, a r ^ 2 = g r η := fun r hr => Real.sq_sqrt (hglm.pos r hr η).le
  have hga' : ∀ r ∈ I, a' r ^ 2 = g r η' := fun r hr => Real.sq_sqrt (hglm.pos r hr η').le
  have hapos : ∀ r ∈ I, 0 < a r := fun r hr => Real.sqrt_pos.mpr (hglm.pos r hr η)
  have hapos' : ∀ r ∈ I, 0 < a' r := fun r hr => Real.sqrt_pos.mpr (hglm.pos r hr η')
  have hg : Integrable (fun r => g r η) ν := hglm.integrable η
  have hg' : Integrable (fun r => g r η') ν := hglm.integrable η'
  have hgs : Integrable (fun r => g r η + g r η') ν := hg.add hg'
  -- integrability of a a'
  have haa : Integrable (fun r => a r * a' r) ν := by
    refine Integrable.mono' ((hg.add hg').div_const 2) (ham.mul ham').aestronglyMeasurable ?_
    filter_upwards [hae] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hapos r hr).le (hapos' r hr).le)]
    have := sq_nonneg (a r - a' r)
    show a r * a' r ≤ (g r η + g r η') / 2
    rw [← hga r hr, ← hga' r hr]; nlinarith
  -- the Lipschitz bound and integrability of the KL integrand
  have hlip : ∀ r ∈ I, |negLogDens g r η' - negLogDens g r η| ≤ σ * |η' - η| := by
    intro r hr
    have hs : Convex ℝ (Set.Icc (-B) B) := convex_Icc _ _
    have h := hs.norm_image_sub_le_of_norm_deriv_le (f := fun η => negLogDens g r η) (C := σ)
      (fun x _ => (hF r hr).1 x) (fun x hx => by
        simpa [Real.norm_eq_abs] using (hF r hr).2 x (abs_le.mpr hx))
      (abs_le.mp hη) (abs_le.mp hη')
    simpa [Real.norm_eq_abs] using h
  have hDint : Integrable (fun r => (negLogDens g r η' - negLogDens g r η) * g r η) ν := by
    have hm : Measurable (fun r => (negLogDens g r η' - negLogDens g r η) * g r η) := by
      unfold negLogDens
      exact (((hgm η').log.neg).sub ((hgm η).log.neg)).mul (hgm η)
    refine Integrable.mono' (hg.const_mul (σ * |η' - η|)) hm.aestronglyMeasurable ?_
    filter_upwards [hae] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hglm.pos r hr η)]
    exact mul_le_mul_of_nonneg_right (hlip r hr) (hglm.pos r hr η).le
  -- Hellinger ≤ KL
  set H := ∫ r, (a r - a' r) ^ 2 ∂ν with hH
  have hHeq : H = ∫ r, (2 * g r η - 2 * (a r * a' r)) ∂ν := by
    have h1 : ∀ᵐ r ∂ν, (a r - a' r) ^ 2 = g r η + g r η' - 2 * (a r * a' r) := by
      filter_upwards [hae] with r hr
      rw [← hga r hr, ← hga' r hr]; ring
    rw [hH, integral_congr_ae h1, integral_sub hgs (haa.const_mul 2),
      integral_add hg hg', integral_sub (hg.const_mul 2) (haa.const_mul 2), integral_const_mul,
      integral_const_mul, hglm.normalized η, hglm.normalized η']
    ring
  have hHle : H ≤ ∫ r, (negLogDens g r η' - negLogDens g r η) * g r η ∂ν := by
    rw [hHeq]
    refine integral_mono_ae ((hg.const_mul 2).sub (haa.const_mul 2)) hDint ?_
    filter_upwards [hae] with r hr
    have hq : 0 < a' r / a r := div_pos (hapos' r hr) (hapos r hr)
    have hlog := Real.log_le_sub_one_of_pos hq
    have hkl : negLogDens g r η' - negLogDens g r η = -2 * Real.log (a' r / a r) := by
      unfold negLogDens
      rw [← hga r hr, ← hga' r hr, Real.log_div (hapos' r hr).ne' (hapos r hr).ne',
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hkl, ← hga r hr]
    have : a r * a' r = a r ^ 2 * (a' r / a r) := by
      field_simp [(hapos r hr).ne']
    rw [this]
    nlinarith [sq_nonneg (a r), (hapos r hr)]
  have hH0 : 0 ≤ H := integral_nonneg fun r => sq_nonneg _
  -- the mean difference
  have hmean : ∀ ε : ℝ, 0 < ε → |meanFn ν g η - meanFn ν g η'| ≤
      Rmax * (ε / 2) * H + 2 * Rmax / ε := by
    intro ε hε
    have hrg : Integrable (fun r => r * g r η) ν := by
      refine Integrable.mono' (hg.const_mul Rmax) ((measurable_id.mul (hgm η)).aestronglyMeasurable) ?_
      filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hglm.pos r hr η)]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hr) (hglm.pos r hr η).le
    have hrg' : Integrable (fun r => r * g r η') ν := by
      refine Integrable.mono' (hg'.const_mul Rmax) ((measurable_id.mul (hgm η')).aestronglyMeasurable) ?_
      filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hglm.pos r hr η')]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hr) (hglm.pos r hr η').le
    have hHint : Integrable (fun r => (a r - a' r) ^ 2) ν := by
      have h1 : ∀ᵐ r ∂ν, (a r - a' r) ^ 2 = g r η + g r η' - 2 * (a r * a' r) := by
        filter_upwards [hae] with r hr
        rw [← hga r hr, ← hga' r hr]; ring
      exact ((hg.add hg').sub (haa.const_mul 2)).congr (h1.mono fun r hr => hr.symm)
    have hbound : Integrable (fun r => Rmax * ((ε / 2) * (a r - a' r) ^ 2 +
        (1 / ε) * (g r η + g r η'))) ν :=
      ((hHint.const_mul _).add ((hg.add hg').const_mul _)).const_mul _
    unfold meanFn
    rw [← integral_sub hrg hrg']
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ r, |r * g r η - r * g r η'| ∂ν
        ≤ ∫ r, Rmax * ((ε / 2) * (a r - a' r) ^ 2 + (1 / ε) * (g r η + g r η')) ∂ν := by
          refine integral_mono_ae (hrg.sub hrg').abs hbound ?_
          filter_upwards [hae] with r hr
          rw [← mul_sub, abs_mul, ← hga r hr, ← hga' r hr]
          have hfac : a r ^ 2 - a' r ^ 2 = (a r - a' r) * (a r + a' r) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (hapos r hr).le (hapos' r hr).le)]
          have hr' : |r| ≤ Rmax := abs_le.mpr hr
          have hamgm : |a r - a' r| * (a r + a' r) ≤
              (ε / 2) * (a r - a' r) ^ 2 + (1 / ε) * (a r ^ 2 + a' r ^ 2) := by
            have h1 : |a r - a' r| * (a r + a' r) ≤
                (ε / 2) * |a r - a' r| ^ 2 + (1 / (2 * ε)) * (a r + a' r) ^ 2 := by
              have key : (ε / 2) * |a r - a' r| ^ 2 + (1 / (2 * ε)) * (a r + a' r) ^ 2 -
                  |a r - a' r| * (a r + a' r) = (ε * |a r - a' r| - (a r + a' r)) ^ 2 / (2 * ε) := by
                field_simp; ring
              have : 0 ≤ (ε * |a r - a' r| - (a r + a' r)) ^ 2 / (2 * ε) := by positivity
              linarith
            have h2 : (a r + a' r) ^ 2 ≤ 2 * (a r ^ 2 + a' r ^ 2) := by
              nlinarith [sq_nonneg (a r - a' r)]
            rw [sq_abs] at h1
            have h3 : (1 / (2 * ε)) * (a r + a' r) ^ 2 ≤ (1 / ε) * (a r ^ 2 + a' r ^ 2) := by
              rw [show (1 / ε) * (a r ^ 2 + a' r ^ 2) = (1 / (2 * ε)) * (2 * (a r ^ 2 + a' r ^ 2)) by
                field_simp]
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
            linarith
          have hnn : 0 ≤ |a r - a' r| * (a r + a' r) :=
            mul_nonneg (abs_nonneg _) (add_nonneg (hapos r hr).le (hapos' r hr).le)
          calc |r| * (|a r - a' r| * (a r + a' r)) ≤ Rmax * (|a r - a' r| * (a r + a' r)) :=
                mul_le_mul_of_nonneg_right hr' hnn
            _ ≤ Rmax * ((ε / 2) * (a r - a' r) ^ 2 + (1 / ε) * (a r ^ 2 + a' r ^ 2)) :=
                mul_le_mul_of_nonneg_left hamgm hR.le
      _ = Rmax * (ε / 2) * H + 2 * Rmax / ε := by
          rw [integral_const_mul, integral_add (hHint.const_mul _) (hgs.const_mul _),
            integral_const_mul, integral_const_mul, integral_add hg hg', hglm.normalized η,
            hglm.normalized η', ← hH]
          field_simp
          ring
  -- optimize over ε
  set D := ∫ r, (negLogDens g r η' - negLogDens g r η) * g r η ∂ν with hD
  have hopt := kl_amgm_opt (|meanFn ν g η - meanFn ν g η'|) (Rmax / 2 * D) (2 * Rmax)
    (by have : 0 ≤ D := hH0.trans hHle; positivity) (by positivity) (fun ε hε => by
      have := hmean ε hε
      have h2 : Rmax * (ε / 2) * H ≤ Rmax / 2 * D * ε := by
        have : Rmax * (ε / 2) * H = Rmax / 2 * H * ε := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHle (by positivity)) hε.le
      linarith)
  rcases hopt with h | h
  · rw [← sq_abs]; nlinarith
  · have : |meanFn ν g η - meanFn ν g η'| = 0 := le_antisymm h (abs_nonneg _)
    rw [← sq_abs, this]
    have : 0 ≤ D := hH0.trans hHle
    nlinarith [mul_nonneg (sq_nonneg Rmax) this]

