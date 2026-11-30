-- Prove2me | solution 1 for FoundationsML.ModelSelection.hinge_pointwise_minimizer_unique_sign
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:00.409187+00:00
-- url     : https://prove2.me/submissions/e03573e3-77e8-42c0-9fa4-99bdcc26e6e1

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} (η : X → ℝ) (x : X) :
    (η x ∈ Set.Ioo (1 / 2 : ℝ) 1 → ∀ u, u ≠ 1 →
      PhiLossPointwise η (fun t => max 0 (1 + t)) x 1 <
        PhiLossPointwise η (fun t => max 0 (1 + t)) x u) ∧
    (η x ∈ Set.Ioo (0 : ℝ) (1 / 2) → ∀ u, u ≠ -1 →
      PhiLossPointwise η (fun t => max 0 (1 + t)) x (-1) <
        PhiLossPointwise η (fun t => max 0 (1 + t)) x u) := by
  constructor
  · rintro ⟨h0, h1⟩ u hu
    simp only [PhiLossPointwise]
    norm_num
    rcases lt_or_gt_of_ne hu with hu | hu
    · -- u < 1
      have a1 : max 0 (1 + -u) = 1 - u := max_eq_right (by linarith)
      rw [a1]
      rcases le_or_gt u (-1) with hu' | hu'
      · rw [max_eq_left (by linarith : 1 + u ≤ 0)]
        nlinarith
      · rw [max_eq_right (by linarith : 0 ≤ 1 + u)]
        nlinarith
    · -- u > 1
      rw [max_eq_left (by linarith : 1 + -u ≤ 0), max_eq_right (by linarith : 0 ≤ 1 + u)]
      nlinarith
  · rintro ⟨h0, h1⟩ u hu
    simp only [PhiLossPointwise]
    norm_num
    rcases lt_or_gt_of_ne hu with hu | hu
    · -- u < -1
      rw [max_eq_right (by linarith : 0 ≤ 1 + -u), max_eq_left (by linarith : 1 + u ≤ 0)]
      nlinarith
    · -- u > -1
      have a2 : max 0 (1 + u) = 1 + u := max_eq_right (by linarith)
      rw [a2]
      rcases le_or_gt 1 u with hu' | hu'
      · rw [max_eq_left (by linarith : 1 + -u ≤ 0)]
        nlinarith
      · rw [max_eq_right (by linarith : 0 ≤ 1 + -u)]
        nlinarith
