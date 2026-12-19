-- Prove2me | solution 1 for PriorAgnosticAgg.regret_normalize_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:58:33.915088+00:00
-- url     : https://prove2.me/submissions/0b60b904-f35f-4767-9950-b1e3a4cd799e

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_2e.hex_9d.Def_PriorAgnosticAgg_normInst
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


/-- conditional expectations of `[0,1]`-valued measurable functions lie in `[0,1]` a.e. -/
lemma condExp_mem_Icc (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (g : Bool × I.S₁ × I.S₂ → ℝ)
    (hgm : @Measurable _ _ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) _ g) (hg : ∀ p, g p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, condExp m I.law g p ∈ Icc (0:ℝ) 1 := by
  have hgi : Integrable g I.law := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hg p).1, (hg p).2])
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law g :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (hg p).1)
  have h1 : condExp m I.law g ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono hgi (integrable_const _) (Filter.Eventually.of_forall fun p => (hg p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩

/-- the event `θ = θ₂` -/
def highSet : Set (Bool × I.S₁ × I.S₂) := {p | p.1 = true}

lemma measurableSet_highSet : MeasurableSet I.highSet :=
  measurable_fst (measurableSet_singleton true)

lemma highInd_eq : I.highInd = I.highSet.indicator 1 := by
  funext p; unfold highInd highSet; by_cases h : p.1 = true <;> simp [h]

lemma measurable_highInd : Measurable I.highInd := by
  rw [highInd_eq]; exact measurable_one.indicator I.measurableSet_highSet

lemma highInd_mem (p : Bool × I.S₁ × I.S₂) : I.highInd p ∈ Icc (0:ℝ) 1 := by
  unfold highInd; split_ifs <;> norm_num

lemma integrable_highInd : Integrable I.highInd I.law :=
  Integrable.of_bound I.measurable_highInd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(I.highInd_mem p).1, (I.highInd_mem p).2])


lemma theta_eq : I.theta = fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p := by
  funext p; unfold theta stateVal highInd; split_ifs <;> ring

lemma condExp_theta (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    condExp m I.law I.theta =ᵐ[I.law]
      fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp m I.law I.highInd p := by
  rw [theta_eq]
  have e1 := condExp_add (m := m) (μ := I.law) (integrable_const I.θ₁)
    (I.integrable_highInd.const_mul (I.θ₂ - I.θ₁))
  have e2 := condExp_smul (m := m) (μ := I.law) (I.θ₂ - I.θ₁) I.highInd
  rw [condExp_const hm] at e1
  filter_upwards [e1, e2] with p hp1 hp2
  have : (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p)
      = (fun _ => I.θ₁) + (fun p => (I.θ₂ - I.θ₁) * I.highInd p) := rfl
  rw [this, hp1]
  have : (fun p => (I.θ₂ - I.θ₁) * I.highInd p) = (I.θ₂ - I.θ₁) • I.highInd := rfl
  simp only [Pi.add_apply, this, hp2, Pi.smul_apply, smul_eq_mul]

end Instance

/-- Eqs. (4)-(5) and the scaling identity in the proof of Lemma 3.3 (arXiv:2604.24517v2, pp. 10-11), for
arbitrary signal spaces: if `Δ = θ₂ − θ₁ > 0`, let `π†` be the same structure on the state space
`{0,1}`, with reports `p_i` and omniscient forecast `p₁₂`, and `f†(p₁,p₂) = (f(θ₁+Δp₁, θ₁+Δp₂) − θ₁)/Δ`.
Then `L(f | Θ, π) = Δ² · E_{π†}[(f†(p₁,p₂) − p₁₂)²]`. -/
theorem regret_normalize_general (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hΔ : I.θ₁ < I.θ₂) :
    regret f I = (I.θ₂ - I.θ₁) ^ 2 * ∫ p,
      ((f (I.θ₁ + (I.θ₂ - I.θ₁) * (normInst I).report₁ p) (I.θ₁ + (I.θ₂ - I.θ₁) * (normInst I).report₂ p)
          - I.θ₁) / (I.θ₂ - I.θ₁) - (normInst I).bayes p) ^ 2 ∂(normInst I).law := by
  change _ = (I.θ₂ - I.θ₁) ^ 2 * ∫ p : Bool × I.S₁ × I.S₂,
      ((f (I.θ₁ + (I.θ₂ - I.θ₁) * condExp I.sigma₁ I.law I.highInd p)
          (I.θ₁ + (I.θ₂ - I.θ₁) * condExp I.sigma₂ I.law I.highInd p) - I.θ₁) / (I.θ₂ - I.θ₁)
        - condExp I.sigma₁₂ I.law I.highInd p) ^ 2 ∂I.law
  rw [lemma_2_1 f hf hfm I, ← integral_const_mul]
  have hd : I.θ₂ - I.θ₁ ≠ 0 := by linarith
  refine integral_congr_ae ?_
  filter_upwards [I.condExp_theta _ I.sigma₁_le, I.condExp_theta _ I.sigma₂_le,
    I.condExp_theta _ I.sigma₁₂_le] with p h1 h2 h3
  show (f (condExp I.sigma₁ I.law I.theta p) (condExp I.sigma₂ I.law I.theta p)
    - condExp I.sigma₁₂ I.law I.theta p) ^ 2 = _
  rw [h1, h2, h3]
  field_simp
  ring

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory in
theorem solution (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hΔ : I.θ₁ < I.θ₂) :
    regret f I = (I.θ₂ - I.θ₁) ^ 2 * ∫ p,
      ((f (I.θ₁ + (I.θ₂ - I.θ₁) * (normInst I).report₁ p) (I.θ₁ + (I.θ₂ - I.θ₁) * (normInst I).report₂ p)
          - I.θ₁) / (I.θ₂ - I.θ₁) - (normInst I).bayes p) ^ 2 ∂(normInst I).law :=
  regret_normalize_general f hf hfm I hΔ
