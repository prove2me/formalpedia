-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_bayes_convexity_ineq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:08:22.204865+00:00
-- url     : https://prove2.me/submissions/299e7619-ccbf-4bf3-a84a-a04af800b4e5

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    Φ (-2 * BayesScore η x * u) ≤ PhiLossPointwise η Φ x u := by
  obtain ⟨h0, h1⟩ := hη
  have c := hΦconv.2 (Set.mem_univ (-u)) (Set.mem_univ u) h0 (by linarith : 0 ≤ 1 - η x)
    (by ring)
  simp only [smul_eq_mul] at c
  have e : η x * -u + (1 - η x) * u = -2 * BayesScore η x * u := by
    simp only [BayesScore]; ring
  rw [e] at c
  simpa [PhiLossPointwise] using c
