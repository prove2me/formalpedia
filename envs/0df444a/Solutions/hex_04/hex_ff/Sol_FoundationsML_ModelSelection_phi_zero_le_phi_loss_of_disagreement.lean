-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_zero_le_phi_loss_of_disagreement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:45.442985+00:00
-- url     : https://prove2.me/submissions/a3ff3e1f-df1d-4a0b-8ff5-f28f54d45fab

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Theorems.hex_3a.hex_0e.Thm_FoundationsML_ModelSelection_phi_bayes_convexity_ineq

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (hΦmono : Monotone Φ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hdis : u * BayesScore η x ≤ 0) :
    Φ 0 ≤ PhiLossPointwise η Φ x u := by
  have h1 : Φ 0 ≤ Φ (-2 * BayesScore η x * u) := hΦmono (by nlinarith)
  exact h1.trans (phi_bayes_convexity_ineq η Φ hΦconv x hη u)
