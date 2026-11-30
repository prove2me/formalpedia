-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:56:12.348326+00:00
-- url     : https://prove2.me/submissions/3c449b82-1ef9-4a85-8801-f8ee0ba2d97e

import Mathlib
import Theorems.hex_24.hex_24.Thm_ConsumerMenuComplexity_Independent_theorem_5_6
import Theorems.hex_ec.hex_73.Thm_ConsumerMenuComplexity_Independent_lemma_3_1
import Theorems.hex_1e.hex_10.Thm_ConsumerMenuComplexity_Independent_targetCaps_formula
import Theorems.hex_0d.hex_e0.Thm_ConsumerMenuComplexity_Independent_firstDensity_basic
import Theorems.hex_71.hex_9f.Thm_ConsumerMenuComplexity_Independent_expectedUtility_finite
open MeasureTheory
open scoped NNReal
open ConsumerMenuComplexity.Independent

theorem solution :
    ∃ (D₁ D₂ : Measure ℝ≥0) (α : Fin 2 → ℝ),
      D₁ = firstLaw ∧ D₂ = uniformLaw ∧ α = targetCaps ∧
      IsProbabilityMeasure D₁ ∧ IsProbabilityMeasure D₂ ∧
      Integrable (fun v : ℝ≥0 => (v : ℝ)) D₁ ∧
      Integrable (fun v : ℝ≥0 => (v : ℝ)) D₂ ∧
      ValidCaps α ∧
      α 0 = (∫ v in Set.Ioo (0 : ℝ) 2, firstDensity v * targetUtility v * ((1 + v) / 4)) +
        (∫ v in Set.Ioi (2 : ℝ), firstDensity v) ∧
      α 1 = (∫ v in Set.Ioo (0 : ℝ) 2, firstDensity v * (1 - targetUtility v)) ∧
      UtilityOptimal (productLaw D₁ D₂) α targetMechanism ∧
      (∀ M : Mechanism, UtilityOptimal (productLaw D₁ D₂) α M →
        (nonNullOptions (productLaw D₁ D₂) M).Infinite) := by
  obtain ⟨-, -, -, hP1, hPu, hm1, hm2, -⟩ := firstDensity_basic
  obtain ⟨hcaps, h0, h1⟩ := targetCaps_formula
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hopt, hrig, -⟩ := theorem_5_6
  have hμ : productLaw firstLaw uniformLaw = constructedPrior := rfl
  have : IsProbabilityMeasure constructedPrior := by
    rw [← hμ]; have := hP1; have := hPu; exact Basics.productLaw_isProb _ _
  have hfin : ∃ l : ℝ, lagrangian constructedPrior chosenCosts targetMechanism = (l : EReal) := by
    have := hP1; have := hPu
    obtain ⟨-, hEU, -⟩ := expectedUtility_finite firstLaw uniformLaw hm1 hm2 targetMechanism hopt.1
    rw [hμ] at hEU
    refine ⟨(∫ p, utility targetMechanism (typeAt p.1 p.2) ∂(firstLaw.prod uniformLaw)) -
      (chosenCosts 0 * supply constructedPrior targetMechanism 0 +
        chosenCosts 1 * supply constructedPrior targetMechanism 1), ?_⟩
    rw [lagrangian, hEU, ← EReal.coe_sub]
  have hcost : ∀ i, 0 < chosenCosts i := by
    intro i; fin_cases i <;> simp [chosenCosts]
  obtain ⟨-, hUO, hall⟩ := lemma_3_1 constructedPrior chosenCosts hcost targetMechanism hopt hfin
  refine ⟨firstLaw, uniformLaw, targetCaps, rfl, rfl, rfl, hP1, hPu, hm1, hm2, hcaps, h0, h1,
    ?_, ?_⟩
  · rw [hμ]; exact hUO
  · intro M hM
    rw [hμ] at hM ⊢
    exact (hrig M (hall M hM).1).2
