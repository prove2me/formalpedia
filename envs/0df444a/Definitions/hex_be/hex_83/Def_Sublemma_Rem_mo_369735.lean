-- Prove2me | Definitions.hex_be.hex_83.Def_Sublemma_Rem_mo_369735
-- name    : Sublemma_Rem_mo_369735
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:09.324483+00:00
-- url     : https://prove2.me/theorems/be83fc0f-2518-50c1-9889-392a28828663
-- title:
--   Helpers for mo:369735
-- statement:
--   Lean definitions for Sublemma.MO.mo_369735.
--
--   Source: https://mathoverflow.net/questions/369735
-- source:
--   https://mathoverflow.net/questions/369735

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Sum of the first `k` odd positive integers. -/
def oddSum (k : ℕ) : ℕ :=
  (Finset.range k).sum (fun i => 2 * i + 1)

/-- The maximal number of successful subtractions of successive odd numbers from `n`. -/
def alg (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => oddSum k ≤ n) n

end Problem


