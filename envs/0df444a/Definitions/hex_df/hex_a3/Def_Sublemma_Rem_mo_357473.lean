-- Prove2me | Definitions.hex_df.hex_a3.Def_Sublemma_Rem_mo_357473
-- name    : Sublemma_Rem_mo_357473
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:06.750699+00:00
-- url     : https://prove2.me/theorems/dfa39245-d097-5e39-b0e1-72cb1dbb3b1f
-- title:
--   Helpers for mo:357473
-- statement:
--   Lean definitions for Products of mutually different odd primes that are not of the form `n + φ(n)`.
--
--   Source: https://mathoverflow.net/questions/357473
-- source:
--   https://mathoverflow.net/questions/357473

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `N` is a product of `r` mutually different odd primes. -/
def OddSqfreeProd (r N : ℕ) : Prop :=
  Odd N ∧ Squarefree N ∧ N.primeFactors.card = r

end Problem


