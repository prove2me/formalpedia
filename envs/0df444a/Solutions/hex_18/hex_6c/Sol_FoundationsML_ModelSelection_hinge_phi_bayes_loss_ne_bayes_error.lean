-- Prove2me | solution 1 for FoundationsML.ModelSelection.hinge_phi_bayes_loss_ne_bayes_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:04.238193+00:00
-- url     : https://prove2.me/submissions/1d23a345-88ff-4184-9ca8-703ce00604cc

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution :
    let Φ : ℝ → ℝ := fun u => max 0 (1 + u)
    let η : Unit → ℝ := fun _ => 1 / 4
    (∀ v : ℝ, PhiLossPointwise η Φ () (-1) ≤ PhiLossPointwise η Φ () v) ∧
      ∫ x, PhiLossPointwise η Φ x (-1) ∂(Measure.dirac ()) = 1 / 2 ∧
      ScoringRisk (Measure.dirac ()) η (BayesScore η) = 1 / 4 ∧
      ScoringRisk (Measure.dirac ()) η (fun _ => -1) = 1 / 4 := by
  intro Φ η
  have hval : PhiLossPointwise η Φ () (-1) = 1 / 2 := by
    simp only [PhiLossPointwise, Φ, η]; norm_num
  refine ⟨fun v => ?_, ?_, ?_, ?_⟩
  · rw [hval]
    simp only [PhiLossPointwise, Φ, η]
    have a1 := le_max_right (0 : ℝ) (1 + -v)
    have a2 := le_max_left (0 : ℝ) (1 + -v)
    have b1 := le_max_right (0 : ℝ) (1 + v)
    have b2 := le_max_left (0 : ℝ) (1 + v)
    rcases le_or_gt v (-1) with hv | hv
    · nlinarith
    · nlinarith
  · simp only [integral_dirac]; exact hval
  · simp only [ScoringRisk, BayesScore, η, integral_dirac]; norm_num
  · simp only [ScoringRisk, η, integral_dirac]; norm_num
