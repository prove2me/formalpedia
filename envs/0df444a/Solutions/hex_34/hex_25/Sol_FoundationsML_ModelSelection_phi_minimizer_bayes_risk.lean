-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_minimizer_bayes_risk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:01:42.545849+00:00
-- url     : https://prove2.me/submissions/47549f73-f47a-44db-a7f0-01eb7a149c78

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_7e.hex_d8.Thm_FoundationsML_ModelSelection_excess_error_identity
import Theorems.hex_ee.hex_a9.Thm_FoundationsML_ModelSelection_phi_minimizer_sign

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hΦdiff : HasDerivAt Φ d 0)
    (hd : 0 < d) (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x v, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x v) :
    ScoringRisk DX η hΦstar = ScoringRisk DX η (BayesScore η) := by
  have key := excess_error_identity DX η hη_meas hη hΦstar hΦstar_meas
  have hz : (fun x => |BayesScore η x| *
      (if (hΦstar x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ hΦstar x ∧ BayesScore η x < 0)
        then (1 : ℝ) else 0)) = fun _ => 0 := by
    funext x
    obtain ⟨p, n, _⟩ := phi_minimizer_sign η Φ hΦconv d hΦdiff hd x (hη x) (hΦstar x)
      (hΦstar_min x)
    rcases lt_trichotomy (BayesScore η x) 0 with h | h | h
    · have := n h
      rw [if_neg]; · simp
      rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
    · simp [h]
    · have := p h
      rw [if_neg]; · simp
      rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
  rw [hz, integral_zero, mul_zero] at key
  linarith
