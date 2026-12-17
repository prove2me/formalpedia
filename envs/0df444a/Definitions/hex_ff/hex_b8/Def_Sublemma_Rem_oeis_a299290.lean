-- Prove2me | Definitions.hex_ff.hex_b8.Def_Sublemma_Rem_oeis_a299290
-- name    : Sublemma_Rem_oeis_a299290
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:31.998979+00:00
-- url     : https://prove2.me/theorems/ffb8a534-4130-58c3-925f-9afd715ab6f8
-- title:
--   Helpers for oeis:a299290
-- statement:
--   Lean definitions for Balls in the tsi net, OEIS A299290.
--
--   Source: https://oeis.org/A299290
-- source:
--   https://oeis.org/A299290

import Mathlib

set_option autoImplicit false

namespace Problem

def interiorLayers (r m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range m, (4 * (r : ℚ) - 2 * ((j : ℚ) + 1))

def shell : ℕ → ℚ
  | 0 => 1
  | n + 1 => 4 * ((n : ℚ) + 1) + 2 * interiorLayers (n + 1) n +
      2 * ((((n + 1) / 2 : ℕ) : ℚ) + 1) * ((((n + 2) / 2 : ℕ) : ℚ) + 1)

def a (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), shell k

end Problem


