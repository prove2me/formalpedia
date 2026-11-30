-- Prove2me | solution 1 for FoundationsML.ModelSelection.massart_noise_disagreement_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:19.388429+00:00
-- url     : https://prove2.me/submissions/139b280c-8da0-4071-af74-6364179e0460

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
    (γ : ℝ) (hγ : 0 < γ) (hmassart : ∀ x, γ ≤ |2 * η x - 1|)
    (h : X → ℝ) (hh_meas : Measurable h) :
    DX.real {x | (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)} ≤
      (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) / γ := by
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
  have hpt : ∀ x, ({x | D x} : Set X).indicator 1 x ≤ Z x / γ := by
    intro x
    by_cases hD : D x
    · rw [Set.indicator_of_mem (show x ∈ {x | D x} from hD), Pi.one_apply]
      have hZ : Z x = |2 * η x - 1| := by
        simp only [Z, if_pos hD, mul_one]
        unfold BayesScore
        rw [show 2 * η x - 1 = 2 * (η x - 1 / 2) by ring, abs_mul, abs_two]
      rw [hZ, le_div_iff₀ hγ, one_mul]; exact hmassart x
    · rw [Set.indicator_of_notMem (show x ∉ {x | D x} from hD)]
      apply div_nonneg _ hγ.le
      simp only [Z]; split_ifs <;> positivity
  have hI1 : Integrable (({x | D x} : Set X).indicator (1 : X → ℝ)) DX :=
    (integrable_const (1 : ℝ)).indicator hDmeas
  have hI3 : Integrable (fun x => Z x / γ) DX := hZint.div_const γ
  have hI : ∫ x, ({x | D x} : Set X).indicator 1 x ∂DX ≤ ∫ x, Z x / γ ∂DX :=
    integral_mono hI1 hI3 hpt
  rw [integral_indicator_one hDmeas, integral_div, ← hR] at hI
  exact hI
