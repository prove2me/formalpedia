-- Prove2me | solution 1 for PriorAgnosticAgg.regret_of_equal_states
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:42:54.812818+00:00
-- url     : https://prove2.me/submissions/4e248f28-08df-4f70-9439-e5f8dccfbbb1

import Mathlib
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1

universe u

namespace PriorAgnosticAgg

open MeasureTheory

/-- The degenerate case `Δ = θ₂ − θ₁ = 0` in the proof of Lemma 3.3 (arXiv:2604.24517v2, p. 10): if the
two states coincide, then both reports and the omniscient forecast equal `θ₁` almost surely, and the
regret of every measurable aggregation function is `L(f | Θ, π) = (f(θ₁, θ₁) − θ₁)²`. -/
theorem regret_of_equal_states (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hΔ : I.θ₁ = I.θ₂) :
    I.report₁ =ᵐ[I.law] (fun _ => I.θ₁) ∧ I.report₂ =ᵐ[I.law] (fun _ => I.θ₁) ∧
    I.bayes =ᵐ[I.law] (fun _ => I.θ₁) ∧ regret f I = (f I.θ₁ I.θ₁ - I.θ₁) ^ 2 := by
  have ht : I.theta = fun _ => I.θ₁ := by
    funext p; unfold Instance.theta stateVal; split_ifs <;> simp [hΔ]
  have le1 : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    (measurable_fst.comp measurable_snd).comap_le
  have le2 : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    (measurable_snd.comp measurable_snd).comap_le
  have le12 : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    measurable_snd.comap_le
  have r1 : I.report₁ = fun _ => I.θ₁ := by
    unfold Instance.report₁; rw [ht]; exact condExp_const le1 _
  have r2 : I.report₂ = fun _ => I.θ₁ := by
    unfold Instance.report₂; rw [ht]; exact condExp_const le2 _
  have rb : I.bayes = fun _ => I.θ₁ := by
    unfold Instance.bayes; rw [ht]; exact condExp_const le12 _
  refine ⟨by rw [r1], by rw [r2], by rw [rb], ?_⟩
  rw [lemma_2_1 f hf hfm I, r1, r2, rb]
  simp

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory in
theorem solution (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hΔ : I.θ₁ = I.θ₂) :
    I.report₁ =ᵐ[I.law] (fun _ => I.θ₁) ∧ I.report₂ =ᵐ[I.law] (fun _ => I.θ₁) ∧
    I.bayes =ᵐ[I.law] (fun _ => I.θ₁) ∧ regret f I = (f I.θ₁ I.θ₁ - I.θ₁) ^ 2 :=
  regret_of_equal_states f hf hfm I hΔ
