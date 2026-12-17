-- Prove2me | Definitions.hex_d2.hex_a2.Def_Sublemma_Rem_oeis_A234322
-- name    : Sublemma_Rem_oeis_A234322
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:08.394518+00:00
-- url     : https://prove2.me/theorems/d2a23746-daf2-595a-8b1d-416f19d85f61
-- title:
--   Helpers for oeis:A234322
-- statement:
--   Lean definitions for A234322: percentage of 1's among the first n terms of the Kolakoski sequence.
--
--   Source: https://oeis.org/A234322
-- source:
--   https://oeis.org/A234322

import Mathlib

set_option autoImplicit false

namespace Problem

/-- One generation step: the state is (list, pointer). Append a run of length list[pointer],
with symbol alternating from the last element, then advance the pointer. -/
def stepState (p : List ℕ × ℕ) : List ℕ × ℕ :=
  (p.1 ++ List.replicate (p.1.getD p.2 1) (if p.1.getLast? = some 1 then 2 else 1), p.2 + 1)

/-- A prefix of the Kolakoski sequence after n steps, starting from [1,2,2] with pointer 2.
Its length is at least n+3. -/
def kolList (n : ℕ) : List ℕ := (stepState^[n] ([1, 2, 2], 2)).1

/-- Number of 1's among the first n Kolakoski terms (A156077). -/
def ones (n : ℕ) : ℕ := ((kolList n).take n).count 1

/-- A234322: nearest integer to 100 * ones(n) / n, with ties rounded up, i.e. floor((200c+n)/(2n)). -/
def a (n : ℕ) : ℕ := (200 * ones n + n) / (2 * n)

end Problem


