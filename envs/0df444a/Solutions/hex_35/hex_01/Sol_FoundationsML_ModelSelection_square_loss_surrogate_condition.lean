-- Prove2me | solution 1 for FoundationsML.ModelSelection.square_loss_surrogate_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:30:55.043048+00:00
-- url     : https://prove2.me/submissions/df65057c-2718-4019-9c2a-317e3ba15861

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (x : X) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η (fun t => (1 + t) ^ 2) x u ≤
      PhiLossPointwise η (fun t => (1 + t) ^ 2) x v) :
    |BayesScore η x| ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 : ℝ) *
      (PhiLossPointwise η (fun t => (1 + t) ^ 2) x 0 -
        PhiLossPointwise η (fun t => (1 + t) ^ 2) x u) := by
  have hv := hmin (2 * η x - 1)
  simp only [PhiLossPointwise, BayesScore] at hv ⊢
  rw [Real.rpow_two, Real.rpow_two, sq_abs]
  nlinarith [hv]
