-- Prove2me | solution 1 for FoundationsML.ModelSelection.psi_transform_bounds_attained
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:33.888542+00:00
-- url     : https://prove2.me/submissions/d45dc53f-8872-409c-9d82-e2afb7494af7

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

lemma pst_mul_log_two_mul (x : ℝ) : x * Real.log (2 * x) = x * Real.log 2 + x * Real.log x := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · rw [Real.log_mul (by norm_num) hx]; ring

theorem solution (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2) (fun _ => 0) -
        ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
          (BayesScore (fun _ : Unit => (1 - θ) / 2)) = θ ∧
    ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2) Real.exp (fun _ => 0) -
        ∫ x, 2 * Real.sqrt ((fun _ : Unit => (1 - θ) / 2) x * (1 - (fun _ : Unit => (1 - θ) / 2) x))
          ∂(Measure.dirac ()) = 1 - Real.sqrt (1 - θ ^ 2) ∧
    ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
        (fun t => Real.logb 2 (1 + Real.exp t)) (fun _ => 0) -
        ∫ x, (-((fun _ : Unit => (1 - θ) / 2) x * Real.logb 2 ((fun _ : Unit => (1 - θ) / 2) x)) -
          (1 - (fun _ : Unit => (1 - θ) / 2) x) * Real.logb 2 (1 - (fun _ : Unit => (1 - θ) / 2) x))
          ∂(Measure.dirac ()) =
      ((1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ)) / (2 * Real.log 2) := by
  obtain ⟨h0, h1⟩ := hθ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [ScoringRisk, BayesScore, integral_dirac]
    rcases eq_or_lt_of_le h0 with hz | hz
    · subst hz; norm_num
    · have hneg : (1 - θ) / 2 - 1 / 2 < 0 := by linarith
      simp only [lt_irrefl, if_false, le_refl, if_true, hneg, not_le.mpr hneg]
      ring
  · simp only [ExpectedPhiLoss, PhiLossPointwise, integral_dirac, neg_zero, Real.exp_zero]
    have e : 2 * Real.sqrt ((1 - θ) / 2 * (1 - (1 - θ) / 2)) = Real.sqrt (1 - θ ^ 2) := by
      rw [show (1 - θ) / 2 * (1 - (1 - θ) / 2) = (1 - θ ^ 2) / 2 ^ 2 by ring,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
      ring
    rw [e]; ring
  · simp only [ExpectedPhiLoss, PhiLossPointwise, integral_dirac, neg_zero, Real.exp_zero]
    have e1 : Real.logb 2 (1 + 1) = 1 := by norm_num
    rw [e1]
    set a := (1 - θ) / 2 with ha
    have key : (1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ) =
        2 * ((1 - a) * Real.log (2 * (1 - a))) + 2 * (a * Real.log (2 * a)) := by
      have a1 : 1 + θ = 2 * (1 - a) := by rw [ha]; ring
      have a2 : 1 - θ = 2 * a := by rw [ha]; ring
      rw [a1, a2]; ring
    rw [key, pst_mul_log_two_mul, pst_mul_log_two_mul]
    simp only [Real.logb]
    field_simp
    ring
