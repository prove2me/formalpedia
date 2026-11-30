-- Prove2me | solution 1 for FoundationsML.ModelSelection.tsybakov_noise_disagreement_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:37:26.871724+00:00
-- url     : https://prove2.me/submissions/04c95add-38c4-4e1f-872c-abc53d207d0d

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
import Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (B κ : ℝ) (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h) :
    ∀ t > 0, DX.real {x | (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)} ≤
      (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) / t + B * t ^ κ := by
  intro t ht
  let D : X → Prop := fun x => (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
  let Z : X → ℝ := fun x => 2 * |BayesScore η x| * (if D x then (1 : ℝ) else 0)
  have hb_meas : Measurable (fun x => BayesScore η x) := by
    unfold BayesScore; fun_prop
  have hDmeas : MeasurableSet {x | D x} := by
    have h1 : MeasurableSet {x | h x < 0} := measurableSet_lt hh_meas measurable_const
    have h2 : MeasurableSet {x | 0 ≤ BayesScore η x} := measurableSet_le measurable_const hb_meas
    have h3 : MeasurableSet {x | 0 ≤ h x} := measurableSet_le measurable_const hh_meas
    have h4 : MeasurableSet {x | BayesScore η x < 0} := measurableSet_lt hb_meas measurable_const
    exact (h1.inter h2).union (h3.inter h4)
  have hZmeas : Measurable Z := by
    have : Measurable (fun x => if D x then (1 : ℝ) else 0) :=
      Measurable.ite hDmeas measurable_const measurable_const
    exact (measurable_const.mul hb_meas.abs).mul this
  have hb_le : ∀ x, |BayesScore η x| ≤ 1 / 2 := by
    intro x; unfold BayesScore; rw [abs_le]; constructor <;> linarith [(hη x).1, (hη x).2]
  have hZint : Integrable Z DX :=
    Integrable.of_bound hZmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        have := hb_le x
        have := abs_nonneg (BayesScore η x)
        simp only [Z, Real.norm_eq_abs]
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
  have hR : ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) = ∫ x, Z x ∂DX := by
    rw [excess_error_eq_bayes_score_indicator_diff DX η hη_meas hη h hh_meas]
    congr 1; funext x
    have := bayes_score_indicator_diff_eq_abs (h x) (BayesScore η x)
    simp only [Z, D]
    rw [mul_assoc, this]; ring
  set Sm : Set X := {x | |2 * η x - 1| ≤ t} with hSm
  have hSm_meas : MeasurableSet Sm := measurableSet_le (by fun_prop) measurable_const
  have hpt : ∀ x, ({x | D x} : Set X).indicator 1 x ≤ Sm.indicator 1 x + Z x / t := by
    intro x
    have hZ0 : 0 ≤ Z x / t := by
      apply div_nonneg _ ht.le
      simp only [Z]; split_ifs <;> positivity
    have hi0 : (0 : ℝ) ≤ Sm.indicator 1 x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    by_cases hD : D x
    · rw [Set.indicator_of_mem (show x ∈ {x | D x} from hD), Pi.one_apply]
      by_cases hs : x ∈ Sm
      · rw [Set.indicator_of_mem hs, Pi.one_apply]; linarith
      · have hgt : t < |2 * η x - 1| := lt_of_not_ge hs
        have hZ : Z x = |2 * η x - 1| := by
          simp only [Z, if_pos hD, mul_one]
          unfold BayesScore
          rw [show 2 * η x - 1 = 2 * (η x - 1 / 2) by ring, abs_mul, abs_two]
        have : 1 < Z x / t := by rw [hZ, lt_div_iff₀ ht]; linarith
        linarith
    · rw [Set.indicator_of_notMem (show x ∉ {x | D x} from hD)]; linarith
  have hI1 : Integrable (({x | D x} : Set X).indicator (1 : X → ℝ)) DX :=
    (integrable_const (1 : ℝ)).indicator hDmeas
  have hI2 : Integrable (Sm.indicator (1 : X → ℝ)) DX := (integrable_const (1 : ℝ)).indicator hSm_meas
  have hI3 : Integrable (fun x => Z x / t) DX := hZint.div_const t
  have hI : ∫ x, ({x | D x} : Set X).indicator 1 x ∂DX ≤ ∫ x, (Sm.indicator 1 x + Z x / t) ∂DX :=
    integral_mono hI1 (hI2.add hI3) hpt
  rw [integral_add hI2 hI3, integral_indicator_one hDmeas, integral_indicator_one hSm_meas,
    integral_div, ← hR] at hI
  have := htsy t ht
  show DX.real {x | D x} ≤ _
  linarith
