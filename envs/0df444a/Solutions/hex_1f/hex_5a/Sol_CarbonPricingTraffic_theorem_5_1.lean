-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:33.583157+00:00
-- url     : https://prove2.me/submissions/c4f4eac9-a885-4efe-af47-76ecfef8e70c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
import Theorems.hex_63.hex_6d.Thm_CarbonPricingTraffic_theorem_5_1_continuous_selection
import Theorems.hex_de.hex_0e.Thm_CarbonPricingTraffic_theorem_5_1_algorithm

open CarbonPricingTraffic in
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : PANetwork) (hN : N.WellFormed),
        ∃ (x : ℝ → Fin N.nI × Fin N.nE → ℝ) (n : ℕ),
          (∀ s : ℝ, 0 ≤ s → ∃ y ∈ N.WEq hN s, N.ceFlow y = x s) ∧
          IsContPiecewiseAffine x n ∧
          (n : ℝ) ≤ C * 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE) ∧
      ∃ alg : List Bool → List Bool, Computable alg ∧
        ∀ (D : RatNetwork) (hD : D.toPANetwork.WellFormed),
          ∃ (n : ℕ) (t : Fin (n + 1) → ℚ) (X : Fin (n + 1) → Fin D.nI × Fin D.nE → ℚ),
            alg D.encode = encCurve n t X ∧ t 0 = 0 ∧ StrictMono t ∧
            (n : ℝ) ≤ C * 2 ^ (D.nI * D.nE) * ((D.K : ℝ) + 1) ^ D.nE ∧
            ∀ f : ℝ → Fin D.nI × Fin D.nE → ℝ,
              IsInterpolant f (fun k => (t k : ℝ)) (fun k ie => (X k ie : ℝ)) →
                ∀ s : ℝ, 0 ≤ s → ∃ y ∈ D.toPANetwork.WEq hD s, D.toPANetwork.ceFlow y = f s := by
  obtain ⟨C₂, hC₂, alg, halg, hD⟩ := theorem_5_1_algorithm
  have hmono : ∀ (C C' : ℝ) (a b : ℕ) (K : ℕ) (n : ℕ), C ≤ C' →
      (n : ℝ) ≤ C * 2 ^ (a * b) * ((K : ℝ) + 1) ^ b →
      (n : ℝ) ≤ C' * 2 ^ (a * b) * ((K : ℝ) + 1) ^ b := by
    intro C C' a b K n hCC h
    have h1 : (0 : ℝ) ≤ 2 ^ (a * b) * ((K : ℝ) + 1) ^ b := by positivity
    calc (n : ℝ) ≤ C * 2 ^ (a * b) * ((K : ℝ) + 1) ^ b := h
      _ = C * (2 ^ (a * b) * ((K : ℝ) + 1) ^ b) := by ring
      _ ≤ C' * (2 ^ (a * b) * ((K : ℝ) + 1) ^ b) := mul_le_mul_of_nonneg_right hCC h1
      _ = C' * 2 ^ (a * b) * ((K : ℝ) + 1) ^ b := by ring
  refine ⟨max 2 C₂, lt_max_of_lt_left two_pos, fun N hN => ?_, alg, halg, fun D hDw => ?_⟩
  · obtain ⟨x, n, h1, h2, h3⟩ := theorem_5_1_continuous_selection N hN
    exact ⟨x, n, h1, h2, hmono _ _ _ _ _ _ (le_max_left _ _) h3⟩
  · obtain ⟨n, t, X, e1, e2, e3, e4, e5⟩ := hD D hDw
    exact ⟨n, t, X, e1, e2, e3, hmono _ _ _ _ _ _ (le_max_right _ _) e4, e5⟩
