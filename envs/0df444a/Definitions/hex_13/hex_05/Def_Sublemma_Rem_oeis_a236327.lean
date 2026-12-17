-- Prove2me | Definitions.hex_13.hex_05.Def_Sublemma_Rem_oeis_a236327
-- name    : Sublemma_Rem_oeis_a236327
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:18:13.369128+00:00
-- url     : https://prove2.me/theorems/1305fcac-c708-5e03-84b3-427fd68a44b9
-- title:
--   Helpers for oeis:a236327
-- statement:
--   Lean definitions for OEIS A236327: the curves of half circles on 5 center points close up, and the length after n rotations of the curve o....
--
--   Source: https://oeis.org/A236327 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A236327 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `start c s k` is the coordinate where half circle k begins, for the curve whose half circles
have centers `c 0, c 1, ...` and whose first half circle begins at `s`: a half circle ends at the
mirror image of its beginning in its center, and the next half circle begins there. -/
def start (c : ℕ → ℤ) (s : ℤ) : ℕ → ℤ
  | 0 => s
  | (k + 1) => 2 * c k - start c s k

/-- `ctr p k` is the center of half circle k when point j + 1 sits at coordinate `p j`
(j = 0, ..., 4): the half circles are centered at points 1, 2, 3, 4, 5, 1, 2, ... -/
def ctr (p : Fin 5 → ℤ) (k : ℕ) : ℤ := p ⟨k % 5, Nat.mod_lt k (by norm_num)⟩

/-- The form 1, 2, 3, 4, 5 of A236327: point j sits at coordinate j. -/
def place : Fin 5 → ℤ := ![1, 2, 3, 4, 5]

/-- A236327: the radius of half circle k; the first half circle begins at coordinate 0. -/
def radius (k : ℕ) : ℤ := |start (ctr place) 0 k - ctr place k|

/-- `nz i` is the number of the i-th half circle of nonzero radius, i = 0, 1, 2, ... -/
noncomputable def nz (i : ℕ) : ℕ := Nat.nth (fun k => radius k ≠ 0) i

/-- A236327 (offset 1): the total length of the first n rotations divided by Pi. One rotation is
two consecutive half circles of nonzero radius, so this is the sum of the radii of the first 2n
half circles of nonzero radius. -/
noncomputable def a (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n), radius (nz i)

/-- The form given by a permutation σ of {0, ..., 4}: point j + 1 sits at coordinate σ(j) + 1. -/
def form (σ : Equiv.Perm (Fin 5)) : Fin 5 → ℤ := fun j => ((σ j : ℕ) : ℤ) + 1

end Problem


