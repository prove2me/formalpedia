-- Prove2me | solution 1 for FoundationsML.ModelSelection.exp_loss_excess_risk_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:47:34.503539+00:00
-- url     : https://prove2.me/submissions/cc56c8a5-b4d4-4e8e-9f97-c7732004b80f

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX =
      ∫ x, (Real.sqrt (η x) * Real.exp (-h x / 2) -
        Real.sqrt (1 - η x) * Real.exp (h x / 2)) ^ 2 ∂DX := by
  have hpt : ∀ x, PhiLossPointwise η Real.exp x (h x) - 2 * Real.sqrt (η x * (1 - η x)) =
      (Real.sqrt (η x) * Real.exp (-h x / 2) - Real.sqrt (1 - η x) * Real.exp (h x / 2)) ^ 2 := by
    intro x
    obtain ⟨h0, h1⟩ := hη x
    simp only [PhiLossPointwise]
    have s1 : Real.sqrt (η x) ^ 2 = η x := Real.sq_sqrt h0
    have s2 : Real.sqrt (1 - η x) ^ 2 = 1 - η x := Real.sq_sqrt (by linarith)
    have e1 : Real.exp (-h x / 2) ^ 2 = Real.exp (-h x) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (h x / 2) ^ 2 = Real.exp (h x) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (-h x / 2) * Real.exp (h x / 2) = 1 := by
      rw [← Real.exp_add, show -h x / 2 + h x / 2 = 0 by ring, Real.exp_zero]
    have sq : Real.sqrt (η x * (1 - η x)) = Real.sqrt (η x) * Real.sqrt (1 - η x) :=
      Real.sqrt_mul h0 _
    rw [sq]
    have : (Real.sqrt (η x) * Real.exp (-h x / 2) - Real.sqrt (1 - η x) * Real.exp (h x / 2)) ^ 2 =
        Real.sqrt (η x) ^ 2 * Real.exp (-h x / 2) ^ 2 + Real.sqrt (1 - η x) ^ 2 *
          Real.exp (h x / 2) ^ 2 - 2 * (Real.sqrt (η x) * Real.sqrt (1 - η x)) *
          (Real.exp (-h x / 2) * Real.exp (h x / 2)) := by ring
    rw [this, s1, s2, e1, e2, e3]
    ring
  have hg_int : Integrable (fun x => 2 * Real.sqrt (η x * (1 - η x))) DX := by
    refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 2
      (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨h0, h1⟩ := hη x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : Real.sqrt (η x * (1 - η x)) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    linarith
  unfold ExpectedPhiLoss
  rw [← integral_sub hh_int hg_int]
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)
