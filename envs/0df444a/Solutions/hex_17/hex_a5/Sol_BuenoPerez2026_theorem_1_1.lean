-- Prove2me | solution 1 for BuenoPerez2026.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-19T06:31:44.360552+00:00
-- url     : https://prove2.me/submissions/96a0a4d8-078b-441d-aad2-faf89aba513e

import Theorems.hex_5b.hex_2f.Thm_BuenoPerez2026_exists_beta_eq_tau
import Theorems.hex_b3.hex_2b.Thm_BuenoPerez2026_lower_bound

open BuenoPerez2026

/-- The minimum in Bueno and Pérez, Theorem 1.1. -/
theorem solution (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {β : ℝ | ∃ G : SimpleGraph (Fin n), beta G = β} (tau n) := by
  refine ⟨exists_beta_eq_tau n hn, ?_⟩
  rintro _ ⟨G, rfl⟩
  exact lower_bound n hn G
