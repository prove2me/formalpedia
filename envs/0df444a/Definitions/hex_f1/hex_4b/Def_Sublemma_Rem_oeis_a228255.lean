-- Prove2me | Definitions.hex_f1.hex_4b.Def_Sublemma_Rem_oeis_a228255
-- name    : Sublemma_Rem_oeis_a228255
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:22.117461+00:00
-- url     : https://prove2.me/theorems/f14ba4b1-5285-517f-9cce-5fd8b7db25f0
-- title:
--   Helpers for oeis:a228255
-- statement:
--   Lean definitions for A228255: Number of third differences of arrays of length n+3 of numbers in 0..3..
--
--   Source: https://oeis.org/A228255
-- source:
--   https://oeis.org/A228255

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The third difference array of `x : Fin (n + 3) → Fin 4`, of length `n` with entries in `ℤ`. -/
def thirdDiff (n : ℕ) (x : Fin (n + 3) → Fin 4) : Fin n → ℤ :=
  fun i => (x ⟨i.1 + 3, by omega⟩ : ℤ) - 3 * (x ⟨i.1 + 2, by omega⟩ : ℤ) +
    3 * (x ⟨i.1 + 1, by omega⟩ : ℤ) - (x ⟨i.1, by omega⟩ : ℤ)

/-- OEIS A228255 (offset 1): number of distinct third differences of arrays of length `n + 3`
of numbers in `{0, 1, 2, 3}`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.image (thirdDiff n)).card

end Problem


