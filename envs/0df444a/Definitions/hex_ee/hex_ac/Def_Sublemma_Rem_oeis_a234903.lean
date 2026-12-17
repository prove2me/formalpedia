-- Prove2me | Definitions.hex_ee.hex_ac.Def_Sublemma_Rem_oeis_a234903
-- name    : Sublemma_Rem_oeis_a234903
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:55.209232+00:00
-- url     : https://prove2.me/theorems/eeace860-9200-5148-962c-99f200002acc
-- title:
--   Helpers for oeis:a234903
-- statement:
--   Lean definitions for OEIS A234903: the length after n rotations of the curve of half circles on the center points 1, 3, 2 has Stephan's co....
--
--   Source: https://oeis.org/A234903 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A234903 (OEIS Foundation, CC BY-SA 4.0).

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
(j = 0, 1, 2): the half circles are centered at points 1, 2, 3, 1, 2, 3, ... -/
def ctr (p : Fin 3 → ℤ) (k : ℕ) : ℤ := p ⟨k % 3, Nat.mod_lt k (by norm_num)⟩

/-- The form 1, 3, 2 of A234903: point 1 at coordinate 1, point 2 at coordinate 3, point 3 at
coordinate 2. -/
def place : Fin 3 → ℤ := ![1, 3, 2]

/-- A234903: the radius of half circle k; the first half circle begins at coordinate 2. -/
def radius (k : ℕ) : ℤ := |start (ctr place) 2 k - ctr place k|

/-- `nz i` is the number of the i-th half circle of nonzero radius, i = 0, 1, 2, ... -/
noncomputable def nz (i : ℕ) : ℕ := Nat.nth (fun k => radius k ≠ 0) i

/-- A234903 (offset 1): the total length of the first n rotations divided by Pi. One rotation is
two consecutive half circles of nonzero radius, so this is the sum of the radii of the first 2n
half circles of nonzero radius. -/
noncomputable def a (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n), radius (nz i)

end Problem


