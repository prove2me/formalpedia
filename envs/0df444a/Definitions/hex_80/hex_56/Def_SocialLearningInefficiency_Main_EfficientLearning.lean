-- Prove2me | Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
-- name    : SocialLearningInefficiency_Main_EfficientLearning
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:43:28.950919+00:00
-- url     : https://prove2.me/theorems/8056f8b3-ea2f-52f7-bcca-c18fcd80de9c
-- title:
--   Efficient learning by finite expected total mistakes
-- statement:
--   Learning is efficient exactly when the uniform-prior expected infinite-horizon number of incorrect actions is finite.
-- source:
--   arXiv:2602.08812v2, Efficient learning (§2.1), p. 7 (PDF p. 7)

import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates

noncomputable section

open scoped ENNReal BigOperators

namespace SocialLearningInefficiency.Main

/-- Uniform-prior probability that the informed action is wrong at Lean time `n`. -/
def mistakeProbability {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    {p : DisclosurePolicy m} {τ : TransferScheme} (r : Process m p τ) (n : ℕ) : ℝ≥0∞ :=
  (m.highLaw {ω | r.action n ω = false} +
    m.lowLaw {ω | r.action n ω = true}) / 2

/-- Mistake probability before the current private belief is observed. -/
def preSignalMistakeProbability {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω)
    (p : DisclosurePolicy m) (τ : TransferScheme) (n : ℕ) : ℝ≥0∞ :=
  (m.highLaw {ω | preSignalAction p τ n ω = false} +
    m.lowLaw {ω | preSignalAction p τ n ω = true}) / 2

/-- Expected infinite-horizon number of mistakes. -/
def expectedTotalMistakes {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    {p : DisclosurePolicy m} {τ : TransferScheme} (r : Process m p τ) : ℝ≥0∞ :=
  ∑' n : ℕ, mistakeProbability r n

/-- Efficient learning means finite expected total mistakes, exactly as on p. 7. -/
def EfficientLearning {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    {p : DisclosurePolicy m} {τ : TransferScheme} (r : Process m p τ) : Prop :=
  expectedTotalMistakes r < ⊤

end SocialLearningInefficiency.Main


