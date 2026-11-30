-- Prove2me | solution 1 for riemannZeta_eq_zero_re
-- status  : ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-11-21T15:21:32.342642+00:00
-- url     : https://prove2.me/submissions/4d2669c6-1fcf-4ade-90cc-987088690321

import Theorems.hex_47.hex_ba.Thm_rhOfAll
import Mathlib

theorem solution : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2 := by
  exact rhOfAll
