-- Prove2me | Definitions.hex_30.hex_49.Def_Sublemma_Rem_oeis_a213243
-- name    : Sublemma_Rem_oeis_a213243
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:11.723625+00:00
-- url     : https://prove2.me/theorems/3049447d-e28d-525b-bf18-4f602f333afa
-- title:
--   Helpers for oeis:a213243
-- statement:
--   Lean definitions for A213243: Barker's formulas for the number of nonzero cubes in GF(2^n).
--
--   Source: https://oeis.org/A213243
-- source:
--   https://oeis.org/A213243

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- A213243: the number of nonzero cubes in GF(2^n). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : GaloisField 2 n // x ≠ 0 ∧ ∃ y : GaloisField 2 n, y ^ 3 = x}

end Problem


