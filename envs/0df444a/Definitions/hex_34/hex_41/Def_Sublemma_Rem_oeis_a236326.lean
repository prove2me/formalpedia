-- Prove2me | Definitions.hex_34.hex_41.Def_Sublemma_Rem_oeis_a236326
-- name    : Sublemma_Rem_oeis_a236326
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:18:34.41102+00:00
-- url     : https://prove2.me/theorems/3441fed7-5ed1-5c03-8afa-20efb6e8ee0e
-- title:
--   Helpers for oeis:a236326
-- statement:
--   Lean definitions for A236326: a(n)*Pi is the total length of irregular spiral (center points: 1, 2, 3, 4, 5; pattern 1) after n rotations..
--
--   Source: https://oeis.org/A236326
-- source:
--   https://oeis.org/A236326

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `startPt c x₀ k` is the point where half circle k begins, for the curve whose half circles
are centered at `c 0, c 1, ...` and whose first half circle begins at `x₀`: each half circle ends
at the mirror image of its start point in its center, and the next one begins there. -/
def startPt (c : ℕ → ℤ) (x₀ : ℤ) : ℕ → ℤ
  | 0 => x₀
  | (k + 1) => 2 * c k - startPt c x₀ k

/-- A236326: half circle k is centered at point (k mod 5) + 1. -/
def center (k : ℕ) : ℤ := ((k % 5 : ℕ) : ℤ) + 1

/-- A236326: half circle k begins at `pos k`; the first one begins at point 2. -/
def pos (k : ℕ) : ℤ := startPt center 2 k

/-- A236326: the radius of half circle k. -/
def radius (k : ℕ) : ℤ := |pos k - center k|

/-- A236326 (offset 1): the total length of the first n rotations (2n half circles) divided by
Pi, that is, the sum of the first 2n radii. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (2 * n), radius k

/-- The centers for the order σ of the 5 center points: half circle k is centered at point
σ (k mod 5) + 1. -/
def permCenter (σ : Equiv.Perm (Fin 5)) (k : ℕ) : ℤ :=
  ((σ ⟨k % 5, Nat.mod_lt k (by norm_num)⟩ : ℕ) : ℤ) + 1

end Problem


