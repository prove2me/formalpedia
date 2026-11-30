-- Prove2me | solution 1 for FoundationsML.ModelSelection.massart_noise_surrogate_bound_attained_square
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:14:37.813601+00:00
-- url     : https://prove2.me/submissions/58708318-776b-4c75-be7d-e4bec240c2cf

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

theorem solution (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ x : Unit, γ / 2 ≤ |BayesScore (fun _ : Unit => (1 - γ) / 2) x|) ∧
    ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - γ) / 2) (fun _ => 0) -
        ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - γ) / 2)
          (BayesScore (fun _ : Unit => (1 - γ) / 2)) = γ ∧
    γ = 2 * (1 / 2 : ℝ) ^ (2 : ℝ) * (γ / 2) ^ (1 - 2 : ℝ) *
      (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - γ) / 2)
        (fun t => (1 + t) ^ 2) (fun _ => 0) -
      ∫ x, 4 * (fun _ : Unit => (1 - γ) / 2) x * (1 - (fun _ : Unit => (1 - γ) / 2) x)
        ∂(Measure.dirac ())) ∧
    γ = 2 * (1 / 2 : ℝ) ^ (2 : ℝ) * (γ / 2) ^ (1 - 2 : ℝ) *
      (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - γ) / 2)
        (fun t => (max 0 (1 + t)) ^ 2) (fun _ => 0) -
      ∫ x, 4 * (fun _ : Unit => (1 - γ) / 2) x * (1 - (fun _ : Unit => (1 - γ) / 2) x)
        ∂(Measure.dirac ())) := by
  obtain ⟨h0, h1⟩ := hγ
  have hpow : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hinv : (γ / 2) ^ (1 - 2 : ℝ) = 2 / γ := by
    rw [show (1 - 2 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one]
    field_simp
  have key : 2 * (1 / 4 : ℝ) * (2 / γ) * γ ^ 2 = γ := by field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp only [BayesScore]
    rw [show (1 - γ) / 2 - 1 / 2 = -(γ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
  · simp only [ScoringRisk, BayesScore, integral_dirac]
    have hneg : (1 - γ) / 2 - 1 / 2 < 0 := by linarith
    simp only [lt_irrefl, if_false, le_refl, if_true, hneg, not_le.mpr hneg]
    ring
  · simp only [ExpectedPhiLoss, PhiLossPointwise, integral_dirac, neg_zero, add_zero, one_pow]
    rw [hpow, hinv]
    have hsq : ((1 - γ) / 2 * 1 + (1 - (1 - γ) / 2) * 1 - 4 * ((1 - γ) / 2) * (1 - (1 - γ) / 2)) =
      γ ^ 2 := by ring
    rw [hsq, key]
  · simp only [ExpectedPhiLoss, PhiLossPointwise, integral_dirac, neg_zero, add_zero]
    rw [hpow, hinv]
    norm_num
    have hsq' : 1 - 4 * ((1 - γ) / 2) * (1 - (1 - γ) / 2) = γ ^ 2 := by ring
    rw [hsq']
    field_simp
