-- Prove2me | Definitions.hex_9b.hex_05.Def_Sublemma_Rem_oeis_a072933
-- name    : Sublemma_Rem_oeis_a072933
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:24.927596+00:00
-- url     : https://prove2.me/theorems/9b05fb2a-0f5f-5c7b-9a2d-ac3f5463b8dc
-- title:
--   Helpers for oeis:a072933
-- statement:
--   Lean definitions for A072933: Asymptotic density of exceptions to least k with floor((1+1/k)^m) = floor((1+1/m)^k).
--
--   Source: https://oeis.org/A072933
-- source:
--   https://oeis.org/A072933

import Mathlib

set_option autoImplicit false

namespace Problem

open Filter Topology

/-- Least `k ≥ 1` such that `⌊(1 + 1/k)^m⌋ = ⌊(1 + 1/m)^k⌋`. -/
noncomputable def leastK (m : ℕ) : ℕ :=
  sInf { k : ℕ | 1 ≤ k ∧
    Nat.floor ((1 + (1 : ℚ) / (k : ℚ)) ^ m) = Nat.floor ((1 + (1 : ℚ) / (m : ℚ)) ^ k) }

/-- Predicate for membership in A072933. -/
def isTerm (m : ℕ) : Prop :=
  1 ≤ m ∧ (leastK m : ℤ) ≠ round ((m : ℝ) * 91 / 100)

/-- The `n`-th term of A072933 (0-indexed). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth isTerm n

end Problem


