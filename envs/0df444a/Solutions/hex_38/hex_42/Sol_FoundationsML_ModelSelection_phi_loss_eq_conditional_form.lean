-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_loss_eq_conditional_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:10.909052+00:00
-- url     : https://prove2.me/submissions/7167c3ec-682c-4fab-9e22-d8c18b6bbd08

import Mathlib
import Theorems.hex_f8.hex_81.Thm_FoundationsML_ModelSelection_joint_expectation_eq_conditional_form

open MeasureTheory Set

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (D : Measure (X × Bool))
    (hD_pos : ∀ A, MeasurableSet A → D (A ×ˢ {true}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂DX)
    (hD_neg : ∀ A, MeasurableSet A →
      D (A ×ˢ {false}) = ∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂DX)
    (Φ : ℝ → ℝ) (hΦ : Measurable Φ) (h : X → ℝ) (hh : Measurable h) (M : ℝ)
    (hM : ∀ x, |Φ (-h x)| ≤ M ∧ |Φ (h x)| ≤ M) :
    ∫ p, Φ (-((if p.2 then (1 : ℝ) else -1) * h p.1)) ∂D =
      ∫ x, (η x * Φ (-h x) + (1 - η x) * Φ (h x)) ∂DX := by
  have hg : Measurable (fun p : X × Bool => Φ (-((if p.2 then (1 : ℝ) else -1) * h p.1))) := by
    refine measurable_from_prod_countable_left (fun b => ?_)
    cases b
    · simp only [Bool.false_eq_true, if_false, neg_mul, one_mul, neg_neg]
      exact hΦ.comp hh
    · simp only [if_true, one_mul]
      exact hΦ.comp hh.neg
  rw [joint_expectation_eq_conditional_form DX η hη_meas hη D hD_pos hD_neg _ hg M
    (fun p => by rcases p with ⟨x, b⟩; cases b <;> simp [hM x])]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp
