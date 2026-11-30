-- Prove2me | solution 1 for FoundationsML.ModelSelection.scoring_risk_eq_joint_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:10.856289+00:00
-- url     : https://prove2.me/submissions/60317d11-e2ed-447a-b643-bf25596911fb

import Mathlib
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_f8.hex_81.Thm_FoundationsML_ModelSelection_joint_expectation_eq_conditional_form

open MeasureTheory Set

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (D : Measure (X × Bool))
    (hD_pos : ∀ A, MeasurableSet A → D (A ×ˢ {true}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂DX)
    (hD_neg : ∀ A, MeasurableSet A →
      D (A ×ˢ {false}) = ∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂DX)
    (h : X → ℝ) (hh : Measurable h) :
    ∫ p, (if p.2 then (if h p.1 < 0 then (1 : ℝ) else 0) else (if 0 ≤ h p.1 then 1 else 0)) ∂D =
      ScoringRisk DX η h := by
  have m1 : Measurable (fun x => if h x < 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt hh measurable_const) measurable_const measurable_const
  have m2 : Measurable (fun x => if 0 ≤ h x then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const hh) measurable_const measurable_const
  have hg : Measurable (fun p : X × Bool =>
      if p.2 then (if h p.1 < 0 then (1 : ℝ) else 0) else (if 0 ≤ h p.1 then 1 else 0)) := by
    refine measurable_from_prod_countable_left (fun b => ?_)
    cases b
    · simpa using m2
    · simpa using m1
  rw [joint_expectation_eq_conditional_form DX η hη_meas hη D hD_pos hD_neg _ hg 1
    (fun p => by split_ifs <;> norm_num)]
  unfold ScoringRisk
  rfl
