-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:41:45.55692+00:00
-- url     : https://prove2.me/submissions/a76c2207-3869-4383-baba-df4bd50805f3

import Mathlib
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1

universe u
namespace PriorAgnosticAgg
open MeasureTheory Set

namespace Instance
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound I.measurable_theta.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁_le : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
lemma sigma₁_le_sigma₁₂ : I.sigma₁ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.1) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le
lemma sigma₂_le_sigma₁₂ : I.sigma₂ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.2) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

/-- conditional expectations of `θ` lie in `[0,1]` a.e. -/
lemma condExp_theta_mem (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law I.theta :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (I.theta_mem p).1)
  have h1 : condExp m I.law I.theta ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono I.integrable_theta (integrable_const _)
      (Filter.Eventually.of_forall fun p => (I.theta_mem p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩
lemma measurable_report₁ : Measurable I.report₁ :=
  (stronglyMeasurable_condExp.mono I.sigma₁_le).measurable
lemma measurable_report₂ : Measurable I.report₂ :=
  (stronglyMeasurable_condExp.mono I.sigma₂_le).measurable
lemma measurable_bayes : Measurable I.bayes :=
  (stronglyMeasurable_condExp.mono I.sigma₁₂_le).measurable

/-- the squared gap between an aggregation function and the Bayesian forecast is integrable -/
lemma integrable_sq_gap (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f)) :
    Integrable (fun p => (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2) I.law := by
  have hm : Measurable (fun p => (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2) :=
    ((hfm.comp (I.measurable_report₁.prodMk I.measurable_report₂)).sub I.measurable_bayes).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [I.condExp_theta_mem I.sigma₁ I.sigma₁_le, I.condExp_theta_mem I.sigma₂ I.sigma₂_le,
    I.condExp_theta_mem I.sigma₁₂ I.sigma₁₂_le] with p h1 h2 hb
  have hF := hf _ h1 _ h2
  change f (I.report₁ p) (I.report₂ p) ∈ Icc (0:ℝ) 1 at hF
  change I.bayes p ∈ Icc (0:ℝ) 1 at hb
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith [sq_nonneg (f (I.report₁ p) (I.report₂ p) - I.bayes p)]
  · nlinarith [hF.1, hF.2, hb.1, hb.2]

end Instance

/-- A convex combination of aggregation functions is an aggregation function. -/
lemma isAggFn_mix (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    IsAggFn (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) := by
  intro x₁ hx₁ x₂ hx₂
  have h1 := hf x₁ hx₁ x₂ hx₂; have h2 := hg x₁ hx₁ x₂ hx₂
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, ht.1, ht.2]

/-- **Convexity of the regret in the aggregation function.** For Borel measurable aggregation
functions `f, g` and `t ∈ [0,1]`, on every instance,
`L(t f + (1 − t) g | Θ, π) ≤ t L(f | Θ, π) + (1 − t) L(g | Θ, π)`. -/
theorem regret_convex (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (I : Instance.{u}) :
    regret (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) I ≤ t * regret f I + (1 - t) * regret g I := by
  have hmix := isAggFn_mix f g hf hg t ht
  have hmixm : Measurable (Function.uncurry (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂)) :=
    (hfm.const_mul t).add (hgm.const_mul (1 - t))
  rw [lemma_2_1 _ hmix hmixm I, lemma_2_1 f hf hfm I, lemma_2_1 g hg hgm I]
  have iF := I.integrable_sq_gap f hf hfm
  have iG := I.integrable_sq_gap g hg hgm
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iF.const_mul t) (iG.const_mul (1 - t))]
  refine integral_mono (I.integrable_sq_gap _ hmix hmixm) ((iF.const_mul t).add (iG.const_mul (1 - t)))
    (fun p => ?_)
  have key : t * (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2
      + (1 - t) * (g (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2
      - (t * f (I.report₁ p) (I.report₂ p) + (1 - t) * g (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2
      = t * (1 - t) * (f (I.report₁ p) (I.report₂ p) - g (I.report₁ p) (I.report₂ p)) ^ 2 := by ring
  have h0 : 0 ≤ t * (1 - t) * (f (I.report₁ p) (I.report₂ p) - g (I.report₁ p) (I.report₂ p)) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (sq_nonneg _)
  linarith

/-- **Convexity of the worst-case regret.** If `Reg_Π[f] ≤ a` and `Reg_Π[g] ≤ b` over any class `Π` of
instances, then `Reg_Π[t f + (1 − t) g] ≤ t a + (1 − t) b` for every `t ∈ [0,1]`. -/
theorem Reg_convex (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (P : Instance.{u} → Prop) (a b : ℝ)
    (hfa : Reg.{u} f P ≤ (a : EReal)) (hgb : Reg.{u} g P ≤ (b : EReal)) :
    Reg.{u} (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) P ≤ ((t * a + (1 - t) * b : ℝ) : EReal) := by
  refine iSup₂_le (fun I hI => ?_)
  have h1 : ((regret f I : ℝ) : EReal) ≤ a := le_trans (le_iSup₂ (f := fun I (_ : P I) =>
    ((regret f I : ℝ) : EReal)) I hI) hfa
  have h2 : ((regret g I : ℝ) : EReal) ≤ b := le_trans (le_iSup₂ (f := fun I (_ : P I) =>
    ((regret g I : ℝ) : EReal)) I hI) hgb
  rw [EReal.coe_le_coe_iff] at h1 h2 ⊢
  have := regret_convex f g hf hg hfm hgm t ht I
  nlinarith [ht.1, ht.2]

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory Set in
theorem solution (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (P : Instance.{u} → Prop) (a b : ℝ)
    (hfa : Reg.{u} f P ≤ (a : EReal)) (hgb : Reg.{u} g P ≤ (b : EReal)) :
    Reg.{u} (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) P ≤ ((t * a + (1 - t) * b : ℝ) : EReal) :=
  Reg_convex f g hf hg hfm hgm t ht P a b hfa hgb
