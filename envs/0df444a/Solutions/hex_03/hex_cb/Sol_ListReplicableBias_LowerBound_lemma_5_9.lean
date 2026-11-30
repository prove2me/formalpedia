-- Prove2me | solution 1 for ListReplicableBias.LowerBound.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:43:09.227296+00:00
-- url     : https://prove2.me/submissions/12c528d1-fadf-4578-9f44-5f5a05f4754c

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal

open ListReplicableBias.LowerBound in
theorem solution {d : ℕ} (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (χ : (Fin d → ℝ) → (Fin d → ℝ))
    (hχ : ∀ p ∈ region d ε, ‖χ p - p‖ ≤ ε) :
    IsSpernerKKMColoring (1 / 2 - 2 * ε) (1 / 2 + 2 * ε) χ := by
  intro x hx y hy i hxi hyi hxy
  have h1 := hχ x hx
  have h2 := hχ y hy
  have hxy' : ‖x - y‖ ≤ 2 * ε := by
    calc ‖x - y‖ = ‖(χ x - y) - (χ x - x)‖ := by congr 1; abel
      _ ≤ ‖χ x - y‖ + ‖χ x - x‖ := norm_sub_le _ _
      _ = ‖χ y - y‖ + ‖χ x - x‖ := by rw [hxy]
      _ ≤ ε + ε := add_le_add h2 h1
      _ = 2 * ε := by ring
  have hi : ‖(x - y) i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
  rw [Pi.sub_apply, hxi, hyi, Real.norm_eq_abs] at hi
  have : |1 / 2 - 2 * ε - (1 / 2 + 2 * ε)| = 4 * ε := by
    rw [show 1 / 2 - 2 * ε - (1 / 2 + 2 * ε) = -(4 * ε) by ring, abs_neg,
      abs_of_pos (by linarith [hε.1])]
  linarith [hε.1]
