-- Prove2me | Definitions.hex_9f.hex_24.Def_Sublemma_Rem_oeis_a375888
-- name    : Sublemma_Rem_oeis_a375888
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:24:41.684484+00:00
-- url     : https://prove2.me/theorems/9f2405fe-bcdc-578e-8bc7-1e2e96d501d1
-- title:
--   Helpers for oeis:a375888
-- statement:
--   Lean definitions for A375888: Rectangular array: row n shows all k such that n is the number of rises in the trajectory of k in the Collat....
--
--   Source: https://oeis.org/A375888
-- source:
--   https://oeis.org/A375888

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- `k` is in row `n`: the trajectory of `k` first reaches `1` after `m` steps and has exactly `n`
rises (steps `i < m` with `T^[i] k < T^[i + 1] k`). -/
def InRow (n k : ℕ) : Prop :=
  ∃ m : ℕ, T^[m] k = 1 ∧ (∀ i < m, T^[i] k ≠ 1) ∧
    ((Finset.range m).filter (fun i => T^[i] k < T^[i + 1] k)).card = n

end Problem


