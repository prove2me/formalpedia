-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_two_class_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:38:29.909067+00:00
-- url     : https://prove2.me/submissions/1ff4b85c-454b-4db5-bd2f-ae7111ce04b2

import Mathlib

namespace ZL11Aux

lemma deriv_mono {φ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ φ) {a b : ℝ} (hab : a ≤ b)
    (ha : DifferentiableAt ℝ φ a) (hb : DifferentiableAt ℝ φ b) : deriv φ a ≤ deriv φ b := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  exact (hcv.deriv_le_slope (Set.mem_univ a) (Set.mem_univ b) h ha).trans
    (hcv.slope_le_deriv (Set.mem_univ a) (Set.mem_univ b) h hb)

lemma hasDerivAt_V {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) (q t : ℝ) :
    HasDerivAt (fun s => q * φ s + (1 - q) * φ (-s))
      (q * deriv φ t - (1 - q) * deriv φ (-t)) t := by
  have h1 : HasDerivAt φ (deriv φ t) t := (hd t).hasDerivAt
  have h2 : HasDerivAt (fun s => φ (-s)) (deriv φ (-t) * -1) t := by
    have hin : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    exact (hd (-t)).hasDerivAt.comp t hin
  have := (h1.const_mul q).add (h2.const_mul (1 - q))
  exact this.congr_deriv (by ring)

/-- The key sign lemma: there is no point where the `q₁`-slope is negative while the
`q₂`-slope is positive. -/
lemma key {φ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ φ) (hd : Differentiable ℝ φ)
    (hφ' : deriv φ 0 < 0) {q₁ q₂ : ℝ} (hq1 : 0 ≤ q₁) (hq12 : q₁ < q₂) (hq2 : q₂ ≤ 1) (t : ℝ)
    (h1 : q₁ * deriv φ t - (1 - q₁) * deriv φ (-t) < 0) :
    q₂ * deriv φ t - (1 - q₂) * deriv φ (-t) ≤ 0 := by
  by_contra h2
  push Not at h2
  have hsum : 0 < deriv φ t + deriv φ (-t) := by
    have : 0 < (q₂ - q₁) * (deriv φ t + deriv φ (-t)) := by nlinarith
    exact pos_of_mul_pos_right this (by linarith)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hm : deriv φ t ≤ deriv φ 0 := deriv_mono hcv ht.le (hd t) (hd 0)
    have hp : 0 < deriv φ (-t) := by linarith
    have : q₂ * deriv φ t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 0 ≤ (1 - q₂) * deriv φ (-t) := mul_nonneg (by linarith) hp.le
    linarith
  · simp at hsum; linarith
  · have hm : deriv φ (-t) ≤ deriv φ 0 := deriv_mono hcv (by linarith) (hd _) (hd 0)
    have hp : 0 < deriv φ t := by linarith
    have : 0 ≤ q₁ * deriv φ t := mul_nonneg hq1 hp.le
    have : (1 - q₁) * deriv φ (-t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

end ZL11Aux

open ZL11Aux

theorem solution (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ)
    (hd0 : deriv φ 0 < 0) (q₁ q₂ f₁ f₂ : ℝ) (hq1 : 0 ≤ q₁) (hq12 : q₁ < q₂) (hq2 : q₂ ≤ 1)
    (hf : f₂ ≤ f₁) :
    ∃ t, f₂ ≤ t ∧ t ≤ f₁ ∧
      2 * ((q₁ + q₂) / 2 * φ t + (1 - (q₁ + q₂) / 2) * φ (-t)) ≤
        (q₁ * φ f₁ + (1 - q₁) * φ (-f₁)) + (q₂ * φ f₂ + (1 - q₂) * φ (-f₂)) := by
  set h₁ : ℝ → ℝ := fun s => q₁ * φ s + (1 - q₁) * φ (-s) with hh₁
  set h₂ : ℝ → ℝ := fun s => q₂ * φ s + (1 - q₂) * φ (-s) with hh₂
  set d₁ : ℝ → ℝ := fun t => q₁ * deriv φ t - (1 - q₁) * deriv φ (-t) with hd₁
  set d₂ : ℝ → ℝ := fun t => q₂ * deriv φ t - (1 - q₂) * deriv φ (-t) with hd₂
  have H₁ : ∀ t, HasDerivAt h₁ (d₁ t) t := fun t => hasDerivAt_V hdiff q₁ t
  have H₂ : ∀ t, HasDerivAt h₂ (d₂ t) t := fun t => hasDerivAt_V hdiff q₂ t
  have hcont₁ : Continuous h₁ := continuous_iff_continuousAt.2 fun t => (H₁ t).continuousAt
  have hcont₂ : Continuous h₂ := continuous_iff_continuousAt.2 fun t => (H₂ t).continuousAt
  have hmono₁ : Monotone d₁ := by
    intro a b hab
    have h1 := deriv_mono hconv hab (hdiff a) (hdiff b)
    have h2 := deriv_mono hconv (neg_le_neg hab) (hdiff (-b)) (hdiff (-a))
    have : 0 ≤ 1 - q₁ := by linarith
    simp only [hd₁]
    nlinarith [mul_le_mul_of_nonneg_left h1 hq1, mul_le_mul_of_nonneg_left h2 this]
  -- the threshold point
  set A : Set ℝ := insert f₂ {t | t ∈ Set.Icc f₂ f₁ ∧ d₁ t < 0} with hA
  have hAne : A.Nonempty := ⟨f₂, Set.mem_insert _ _⟩
  have hAbdd : BddAbove A := by
    refine ⟨f₁, fun t ht => ?_⟩
    rcases ht with rfl | ht
    · exact hf
    · exact ht.1.2
  set c := sSup A with hc
  have hcl : f₂ ≤ c := le_csSup hAbdd (Set.mem_insert _ _)
  have hcu : c ≤ f₁ := csSup_le hAne fun t ht => by
    rcases ht with rfl | ht
    · exact hf
    · exact ht.1.2
  refine ⟨c, hcl, hcu, ?_⟩
  -- h₁ is monotone on [c, f₁]
  have hm₁ : h₁ c ≤ h₁ f₁ := by
    have hmon : MonotoneOn h₁ (Set.Icc c f₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c f₁) hcont₁.continuousOn
        (fun t _ => (H₁ t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(H₁ t).deriv]
      by_contra hneg
      push Not at hneg
      have : t ∈ A := Or.inr ⟨⟨by linarith [ht.1], ht.2.le⟩, hneg⟩
      have := le_csSup hAbdd this
      linarith [ht.1]
    exact hmon ⟨le_rfl, hcu⟩ ⟨hcu, le_rfl⟩ hcu
  -- h₂ is antitone on [f₂, c]
  have hm₂ : h₂ c ≤ h₂ f₂ := by
    have hant : AntitoneOn h₂ (Set.Icc f₂ c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc f₂ c) hcont₂.continuousOn
        (fun t _ => (H₂ t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(H₂ t).deriv]
      obtain ⟨t', ht'A, htt'⟩ := exists_lt_of_lt_csSup hAne ht.2
      rcases ht'A with rfl | ht'
      · linarith [ht.1]
      · exact key hconv hdiff hd0 hq1 hq12 hq2 t
          (lt_of_le_of_lt (hmono₁ htt'.le) ht'.2)
    exact hant ⟨le_rfl, hcl⟩ ⟨hcl, le_rfl⟩ hcl
  have : 2 * ((q₁ + q₂) / 2 * φ c + (1 - (q₁ + q₂) / 2) * φ (-c)) = h₁ c + h₂ c := by
    simp only [hh₁, hh₂]; ring
  rw [this]
  exact add_le_add hm₁ hm₂
