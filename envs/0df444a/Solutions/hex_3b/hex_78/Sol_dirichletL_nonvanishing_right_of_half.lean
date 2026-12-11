-- Prove2me | solution 1 for dirichletL_nonvanishing_right_of_half
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:39:42.183551+00:00
-- url     : https://prove2.me/submissions/03518007-2351-41a2-ab0d-e7a2f1faa891

import Mathlib
import Theorems.hex_a2.hex_85.Thm_AlpoegeClaudeRH_EveryCharacter

theorem solution :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  AlpoegeClaudeRH.EveryCharacter
