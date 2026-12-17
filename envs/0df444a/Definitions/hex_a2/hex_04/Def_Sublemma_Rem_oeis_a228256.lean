-- Prove2me | Definitions.hex_a2.hex_04.Def_Sublemma_Rem_oeis_a228256
-- name    : Sublemma_Rem_oeis_a228256
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:32.85858+00:00
-- url     : https://prove2.me/theorems/a20471e2-2c4a-56bd-bd4f-f332464d654b
-- title:
--   Helpers for oeis:a228256
-- statement:
--   Lean definitions for A228256: Number of third differences of arrays of length n+3 of numbers in 0..4..
--
--   Source: https://oeis.org/A228256
-- source:
--   https://oeis.org/A228256

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The third difference array of `x : Fin (n + 3) → Fin 5`, of length `n` with entries in `ℤ`. -/
def thirdDiff (n : ℕ) (x : Fin (n + 3) → Fin 5) : Fin n → ℤ :=
  fun i => (x ⟨i.1 + 3, by omega⟩ : ℤ) - 3 * (x ⟨i.1 + 2, by omega⟩ : ℤ) +
    3 * (x ⟨i.1 + 1, by omega⟩ : ℤ) - (x ⟨i.1, by omega⟩ : ℤ)

/-- OEIS A228256 (offset 1): number of distinct third differences of arrays of length `n + 3`
of numbers in `{0, 1, 2, 3, 4}`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.image (thirdDiff n)).card

end Problem


