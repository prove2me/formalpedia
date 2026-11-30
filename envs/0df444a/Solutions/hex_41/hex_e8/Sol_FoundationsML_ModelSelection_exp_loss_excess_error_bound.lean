-- Prove2me | solution 1 for FoundationsML.ModelSelection.exp_loss_excess_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:59.471659+00:00
-- url     : https://prove2.me/submissions/9841f794-0faf-43b3-8e74-b5984c2f976d

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_8c.hex_b9.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_v2
import Theorems.hex_a0.hex_be.Thm_FoundationsML_ModelSelection_exp_loss_surrogate_condition

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Real.exp x (hΦstar x) ≤
      PhiLossPointwise η Real.exp x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Real.exp x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      Real.sqrt 2 * (ExpectedPhiLoss DX η Real.exp h -
        ExpectedPhiLoss DX η Real.exp hΦstar) ^ (1 / 2 : ℝ) := by
  have hmono : Monotone Real.exp := Real.exp_monotone
  have key := convex_surrogate_bound_v2 DX η hη_meas hη Real.exp convexOn_exp hmono
    hΦstar hΦstar_meas hΦstar_min hΦstar_int 2 (1 / Real.sqrt 2) (by norm_num)
    (by positivity)
    (fun x => exp_loss_surrogate_condition η x (hη x) (hΦstar x) (hΦstar_min x))
    h hh_meas hh_int
  have e : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : 0 < Real.sqrt 2 := by positivity
    field_simp; linarith
  rw [e] at key
  simpa using key
