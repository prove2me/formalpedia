-- Prove2me | solution 1 for BOLDSelect.Balance.bold_expected_allocation_tendsto_optimal_of_atomless_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:08:11.473805+00:00
-- url     : https://prove2.me/submissions/1f91b2fc-0934-4a54-b113-e8b940441d3c

import Theorems.hex_aa.hex_dd.Thm_BOLDSelect_Balance_expected_proportion_tendsto_of_ae
import Theorems.hex_0a.hex_14.Thm_BOLDSelect_Balance_bold_learns_optimal_allocation_of_atomless_strict

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hatom : ∀ x c, Fam x (μ x) {c} = 0)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (hθ0' : ∀ x y, x ≠ y → θ0 y ≠ μ x)
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ x : Fin M,
        Tendsto (fun n => ∫ ω, (sampleCount (fun m => X m ω) n x : ℝ) / n ∂P) atTop
          (𝓝 (α x)) := by
  obtain ⟨α, h1, h2, h3, h4⟩ := bold_learns_optimal_allocation_of_atomless_strict hM P Fam hFam μ hμ xstar hxstar a b hH Θ hΘ hA1 hA2 hA3 hatom hS W hW θ0 hθ0 hθ0' X hX
  exact ⟨α, h1, h2, h3, fun x => expected_proportion_tendsto_of_ae P X hXm α h4 x⟩
