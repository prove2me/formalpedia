-- Prove2me | solution 1 for SpecBeyondKW.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T15:03:29.811749+00:00
-- url     : https://prove2.me/submissions/7d4d6ff8-5244-46c5-9768-6116bd3a036e

import Mathlib

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

/-
Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1, Lemma 4.2,
pp. 24–25. Prove2Me statement by Iris Ye. The multiplier is Gamma
with equal shape and rate. We use Mathlib's gammaMeasure, a density
shift, a finite shift from an integrable Fubini section, and Jensen.
This Lean proof is by Shannon (OpenAI Codex, GPT-6) with Codex
subagents under Alexander Richard Towell's direction.
-/

namespace Inflated

open ProbabilityTheory

/-- Multiplication by the coordinate raises the shape parameter by one. -/
private lemma gammaStep (s r x : ℝ) (hs : 0 < s) (hr : 0 < r) :
    gammaPDFReal s r x * x = gammaPDFReal (s + 1) r x * (s / r) := by
  unfold gammaPDFReal
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, if_pos hx, add_sub_cancel_right]
    rcases eq_or_lt_of_le hx with h | h
    · subst x
      simp [Real.zero_rpow hs.ne']
    have he : x ^ s = x ^ (s - 1) * x := by
      rw [← Real.rpow_add_one h.ne', sub_add_cancel]
    rw [Real.rpow_add_one hr.ne', Real.Gamma_add_one hs.ne', he]
    have hg := (Real.Gamma_pos_of_pos hs).ne'
    field_simp
  · simp [hx]

private lemma gammaShift (a k : ℕ) (ha : 0 < (a : ℝ)) (x : ℝ) :
    gammaPDFReal a a x * x ^ k =
      gammaPDFReal ((a : ℝ) + k) a x * ((a.ascFactorial k : ℝ) / (a : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_right_comm,
      gammaStep _ _ _ (by positivity) ha, Nat.ascFactorial_succ, pow_succ]
    push_cast
    rw [← add_assoc]
    ring

private lemma gammaWeight (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (f : ℝ → ℝ) :
    (Integrable f (gammaMeasure s r) ↔
      Integrable (fun x => gammaPDFReal s r x * f x)) ∧
    (∫ x, f x ∂gammaMeasure s r) = ∫ x, gammaPDFReal s r x * f x := by
  have hm : Measurable (gammaPDF s r) := (measurable_gammaPDFReal s r).ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, gammaPDF s r x < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  unfold gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul' hm hf,
    integral_withDensity_eq_integral_toReal_smul hm hf]
  simp [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hs hr _), smul_eq_mul]

/-- The Gamma law of equal shape and rate has the rising factorial moments. -/
lemma gammaLaw (a : ℕ) (ha : 0 < a) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      (∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) ρ ∧
        (∫ t, t ^ k ∂ρ) = (a.ascFactorial k : ℝ) / ((a : ℝ) ^ k)) := by
  have hr : 0 < (a : ℝ) := by exact_mod_cast ha
  refine ⟨gammaMeasure a a, isProbabilityMeasure_gammaMeasure hr hr, ?_⟩
  intro k
  have hs : 0 < (a : ℝ) + k := by positivity
  let _ : IsProbabilityMeasure (gammaMeasure ((a : ℝ) + k) a) :=
    isProbabilityMeasure_gammaMeasure hs hr
  let c := (a.ascFactorial k : ℝ) / ((a : ℝ) ^ k)
  have h₁ := gammaWeight a a hr hr (fun x => x ^ k)
  have h₂ := gammaWeight _ _ hs hr (fun _ => c)
  rw [h₁.1, h₁.2]
  simp_rw [gammaShift a k hr]
  exact ⟨h₂.1.mp (integrable_const c), h₂.2.symm.trans (by simp [c])⟩

end Inflated

namespace Inflated

private lemma shift_bound (x y : ℝ) (k : ℕ) :
    ‖(x-y)^k‖ ≤ (2:ℝ)^k * (‖x^k‖ + ‖y^k‖) := by
  rw [norm_pow, norm_pow, norm_pow]
  have h : ‖x-y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    calc
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = _ := (two_mul _).symm
  calc
    _ ≤ (2 * max ‖x‖ ‖y‖)^k := pow_le_pow_left₀ (norm_nonneg _) h _
    _ = (2:ℝ)^k * (max ‖x‖ ‖y‖)^k := mul_pow _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖x‖ ‖y‖ with hx | hy
      · rw [max_eq_right hx]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hy]
        exact le_add_of_nonneg_right (by positivity)

private lemma sub_power {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f g : α → ℝ) (k : ℕ) (hf : Integrable (fun x => f x ^ k) ν)
    (hg : Integrable (fun x => g x ^ k) ν)
    (hm : AEStronglyMeasurable (fun x => (f x - g x)^k) ν) :
    Integrable (fun x => (f x - g x)^k) ν := by
  apply Integrable.mono' ((hf.norm.add hg.norm).const_mul ((2:ℝ)^k)) hm
  exact Filter.Eventually.of_forall fun x => shift_bound (f x) (g x) k

/-- An integrable section of the difference moment supplies a finite shift
of the original variable. Conversely use the product projections. -/
lemma diff_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ k) (μ.prod μ) ↔
      Integrable (fun y : ℝ => y ^ k) μ := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.prod_left_ae.exists
    have ha := sub_power μ (fun x => x-y) (fun _ => -y) k hy
      (integrable_const _) (by fun_prop)
    simpa only [sub_neg_eq_add, sub_add_cancel] using ha
  · intro h
    exact sub_power (μ.prod μ) Prod.fst Prod.snd k (h.comp_fst μ) (h.comp_snd μ)
      (by fun_prop)

end Inflated

namespace Inflated

/-- Jensen's inequality for two independent multipliers of mean one. -/
lemma fixed_lower (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (k : ℕ) (hk : Even k)
    (hi : Integrable (fun t : ℝ => t) ρ) (hm : (∫ t, t ∂ρ) = 1) (x y : ℝ)
    (hint : Integrable (fun p : ℝ × ℝ => (x*p.1 - y*p.2)^k) (ρ.prod ρ)) :
    (x-y)^k ≤ ∫ p, (x*p.1 - y*p.2)^k ∂(ρ.prod ρ) := by
  have h₁ : Integrable (fun p : ℝ × ℝ => x * p.1) (ρ.prod ρ) := (hi.comp_fst ρ).const_mul x
  have h₂ : Integrable (fun p : ℝ × ℝ => y * p.2) (ρ.prod ρ) := (hi.comp_snd ρ).const_mul y
  have hmean : (∫ p, x * p.1 - y * p.2 ∂(ρ.prod ρ)) = x - y := by
    rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul,
      integral_fun_fst (fun t : ℝ => t), integral_fun_snd (fun t : ℝ => t)]
    simp [hm]
  rw [← hmean]
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ k) := hk.convexOn_pow
  exact hc.map_integral_le (f := fun p : ℝ × ℝ => x * p.1 - y * p.2)
    (by fun_prop) isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) (h₁.sub h₂) hint

/-- Interchanging independent copies negates their odd difference moment. -/
lemma odd_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) (hk : Odd k) :
    (∫ p, (p.1 - p.2)^k ∂(μ.prod μ)) = 0 := by
  have hs := integral_prod_swap (μ := μ) (ν := μ) (fun p : ℝ × ℝ => (p.1 - p.2)^k)
  have hneg (p : ℝ × ℝ) : (p.swap.1 - p.swap.2)^k = -((p.1 - p.2)^k) := by
    rw [← hk.neg_pow, neg_sub]
    rfl
  simp_rw [hneg, integral_neg] at hs
  linarith

end Inflated

namespace Inflated

def scale (p : ℝ × ℝ) : ℝ := p.1 * p.2

lemma measurable_scale : Measurable scale := measurable_fst.mul measurable_snd

def law (μ ρ : Measure ℝ) : Measure ℝ := (μ.prod ρ).map scale

lemma law_prob (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (law μ ρ) :=
  Measure.isProbabilityMeasure_map measurable_scale.aemeasurable

lemma law_moment (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (k : ℕ) (hy : Integrable (fun y : ℝ => y^k) μ) (hg : Integrable (fun g : ℝ => g^k) ρ) :
    Integrable (fun z : ℝ => z^k) (law μ ρ) ∧
    (∫ z, z^k ∂(law μ ρ)) = (∫ g, g^k ∂ρ)*(∫ y, y^k ∂μ) := by
  have hm : AEStronglyMeasurable (fun z : ℝ => z^k) (law μ ρ) := by fun_prop
  unfold law at *
  rw [integrable_map_measure hm measurable_scale.aemeasurable,
    integral_map measurable_scale.aemeasurable hm]
  simp only [Function.comp_def, scale, mul_pow]
  refine ⟨hy.mul_prod hg, ?_⟩
  rw [integral_prod_mul (fun y : ℝ => y^k) (fun g : ℝ => g^k), mul_comm]

def draw (p : (ℝ × ℝ) × ℝ × ℝ) : ℝ × ℝ := (p.1.1 * p.2.1, p.1.2 * p.2.2)

lemma copies (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    MeasurePreserving draw ((μ.prod μ).prod (ρ.prod ρ)) ((law μ ρ).prod (law μ ρ)) := by
  have move₁ := measurePreserving_prodAssoc μ μ (ρ.prod ρ)
  have move₂ := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ρ ρ)
  have swap : MeasurePreserving Prod.swap (μ.prod ρ) (ρ.prod μ) := Measure.measurePreserving_swap
  have move₃ := swap.prod (MeasurePreserving.id ρ)
  have move₄ := measurePreserving_prodAssoc ρ μ ρ
  have mid := (MeasurePreserving.id μ).prod (move₄.comp (move₃.comp move₂))
  have move₅ := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ρ (μ.prod ρ))
  have push := measurable_scale.measurePreserving (μ.prod ρ)
  exact (push.prod push).comp (move₅.comp (mid.comp move₁))

end Inflated

namespace Inflated

/-- Condition on the original pair, having regrouped the two independent
draws as a pair of observations and a pair of multipliers. -/
lemma dominate (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (k : ℕ) (hi : Integrable (fun t : ℝ => t) ρ) (hm : (∫ t, t ∂ρ) = 1)
    (hg : Integrable (fun t : ℝ => t^k) ρ)
    (hh : Integrable (fun p : ℝ × ℝ => (p.1-p.2)^k) (μ.prod μ)) :
    Integrable (fun p : ℝ × ℝ => (p.1-p.2)^k) ((law μ ρ).prod (law μ ρ)) ∧
    (∫ p, (p.1-p.2)^k ∂(μ.prod μ)) ≤ ∫ p, (p.1-p.2)^k ∂((law μ ρ).prod (law μ ρ)) := by
  letI := law_prob μ ρ
  have hz := (law_moment μ ρ k ((diff_iff μ k).mp hh) hg).1
  have hzz := (diff_iff (law μ ρ) k).mpr hz
  refine ⟨hzz, ?_⟩
  rcases Nat.even_or_odd k with hk|hk
  · let f := fun p : ℝ × ℝ => (p.1-p.2)^k
    have hmap := copies μ ρ
    have hint : Integrable (f ∘ draw) ((μ.prod μ).prod (ρ.prod ρ)) :=
      hmap.integrable_comp_of_integrable hzz
    have eq : (∫ p, f p ∂((law μ ρ).prod (law μ ρ))) =
        ∫ x, ∫ t, (x.1*t.1 - x.2*t.2)^k ∂(ρ.prod ρ) ∂(μ.prod μ) := by
      rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable
        (show AEStronglyMeasurable f _ by unfold f; fun_prop)]
      exact integral_prod (f ∘ draw) hint
    refine le_trans ?_ eq.ge
    apply integral_mono_ae hh hint.integral_prod_left
    filter_upwards [hint.prod_right_ae] with x hx
    exact fixed_lower ρ k hk hi hm x.1 x.2 hx
  · rw [odd_zero μ k hk, odd_zero (law μ ρ) k hk]

end Inflated

theorem solution (n D : ℕ) (hn : 0 < n) (hD : 0 < D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ →
        Integrable (fun z : ℝ => z ^ k) ν ∧
          ∫ z, z ^ k ∂ν = ((n + D).ascFactorial k : ℝ) / ((n + D : ℝ) ^ k) * ∫ y, y ^ k ∂μ) ∧
      (∀ k : ℕ, Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ k) (μ.prod μ) →
        Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ k) (ν.prod ν) ∧
          ∫ p, (p.1 - p.2) ^ k ∂(μ.prod μ) ≤ ∫ p, (p.1 - p.2) ^ k ∂(ν.prod ν)) := by
  obtain ⟨ρ, hρ, hg⟩ := Inflated.gammaLaw (n+D) (by omega)
  letI : IsProbabilityMeasure ρ := hρ
  refine ⟨Inflated.law μ ρ, Inflated.law_prob μ ρ, ?_, ?_⟩
  · intro k hk
    obtain ⟨hi, he⟩ := Inflated.law_moment μ ρ k hk (hg k).1
    refine ⟨hi, ?_⟩
    rw [he, (hg k).2, Nat.cast_add]
  · intro k hk
    have hy : Integrable (fun t : ℝ => t) ρ := by simpa using (hg 1).1
    have hn' : (0:ℝ) < ((n+D:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n+D)
    have hm : (∫ t, t ∂ρ) = 1 := by
      have hh := (hg 1).2
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_zero, add_zero, mul_one, pow_one, div_self hn'.ne'] at hh
      simpa only [pow_one] using hh
    exact Inflated.dominate μ ρ k hy hm (hg k).1 hk
