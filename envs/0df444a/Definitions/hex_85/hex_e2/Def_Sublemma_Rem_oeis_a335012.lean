-- Prove2me | Definitions.hex_85.hex_e2.Def_Sublemma_Rem_oeis_a335012
-- name    : Sublemma_Rem_oeis_a335012
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:46.540513+00:00
-- url     : https://prove2.me/theorems/85e2bd99-bbcd-543d-b489-0cc538da2c61
-- title:
--   Helpers for oeis:a335012
-- statement:
--   Lean definitions for Repunit remainders and long-period primes.
--
--   Source: https://oeis.org/A335012
-- source:
--   https://oeis.org/A335012

import Mathlib

set_option autoImplicit false

namespace Problem

def repunit (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, 10^i

def countRemainders (n : ℕ) : ℕ :=
  ((Finset.range n).image fun j => (repunit (j+1) : ZMod n)).card

def isLongPeriodPrime (n : ℕ) : Prop :=
  n = 2 ∨ (n.Prime ∧ n.Coprime 10 ∧ orderOf (10 : ZMod n) = n-1)

end Problem


