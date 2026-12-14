-- Prove2me | solution 1 for MagicSquareSquares.magic_square_total
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T17:05:17.609364+00:00
-- url     : https://prove2.me/submissions/1da0a6af-4153-4607-93d4-b8dc92dded70

import Mathlib

open BigOperators
theorem solution (m : Fin 3 → Fin 3 → ℕ) (t : ℕ)
    (hrows : ∀ i, ∑ j, m i j = t) :
    ∑ i, ∑ j, m i j = 3 * t := by
  simp [hrows]
