-- Prove2me | solution 1 for FoundationsML.ModelSelection.hinge_clipping_and_excess_risk_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:57.083682+00:00
-- url     : https://prove2.me/submissions/addfe3da-d184-4dcd-9675-4b6e4a2fa329

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ x u, PhiLossPointwise η (fun t => max 0 (1 + t)) x (max (-1) (min 1 u)) ≤
      PhiLossPointwise η (fun t => max 0 (1 + t)) x u) ∧
    ∀ h : X → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
      ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) h - ∫ x, 2 * min (η x) (1 - η x) ∂DX =
        ∫ x, |2 * η x - 1| * |h x - (if 1 / 2 ≤ η x then 1 else -1)| ∂DX := by
  refine ⟨?_, ?_⟩
  · intro x u
    obtain ⟨h0, h1⟩ := hη x
    simp only [PhiLossPointwise]
    rcases le_or_gt u (-1) with hu | hu
    · have e1 : min 1 u = u := min_eq_right (by linarith)
      have e2 : max (-1) u = -1 := max_eq_left hu
      rw [e1, e2]
      have a1 : max 0 (1 + -u) = 1 - u := max_eq_right (by linarith)
      have a2 : max 0 (1 + u) = 0 := max_eq_left (by linarith)
      rw [a1, a2]
      norm_num
      nlinarith
    rcases le_or_gt u 1 with hu' | hu'
    · have e1 : min 1 u = u := min_eq_right hu'
      have e2 : max (-1) u = u := max_eq_right hu.le
      rw [e1, e2]
    · have e1 : min 1 u = 1 := min_eq_left hu'.le
      rw [e1]
      norm_num
      have a1 : max 0 (1 + -u) = 0 := max_eq_left (by linarith)
      have a2 : max 0 (1 + u) = 1 + u := max_eq_right (by linarith)
      rw [a1, a2]
      nlinarith
  · intro h hh_meas hclip
    have hpt : ∀ x, PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x) - 2 * min (η x) (1 - η x) =
        |2 * η x - 1| * |h x - (if 1 / 2 ≤ η x then 1 else -1)| := by
      intro x
      obtain ⟨h0, h1⟩ := hη x
      have hc := abs_le.mp (hclip x)
      simp only [PhiLossPointwise]
      have a1 : max 0 (1 + -h x) = 1 - h x := max_eq_right (by linarith)
      have a2 : max 0 (1 + h x) = 1 + h x := max_eq_right (by linarith)
      rw [a1, a2]
      split_ifs with he
      · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonpos (by linarith)]
        ring
      · push Not at he
        rw [min_eq_left (by linarith), abs_of_neg (by linarith),
          abs_of_nonneg (by linarith)]
        ring
    have hf_meas : Measurable fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x) := by
      unfold PhiLossPointwise; fun_prop
    have hf_int : Integrable (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x)) DX := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable 4 (Filter.Eventually.of_forall ?_)
      intro x
      obtain ⟨h0, h1⟩ := hη x
      have hc := abs_le.mp (hclip x)
      simp only [PhiLossPointwise]
      have a1 : max 0 (1 + -h x) = 1 - h x := max_eq_right (by linarith)
      have a2 : max 0 (1 + h x) = 1 + h x := max_eq_right (by linarith)
      rw [a1, a2, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    have hg_meas : Measurable fun x => 2 * min (η x) (1 - η x) := by fun_prop
    have hg_int : Integrable (fun x => 2 * min (η x) (1 - η x)) DX := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 2 (Filter.Eventually.of_forall ?_)
      intro x
      obtain ⟨h0, h1⟩ := hη x
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have : 0 ≤ min (η x) (1 - η x) := le_min h0 (by linarith)
        linarith
      · have : min (η x) (1 - η x) ≤ η x := min_le_left _ _
        linarith
    unfold ExpectedPhiLoss
    rw [← integral_sub hf_int hg_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
