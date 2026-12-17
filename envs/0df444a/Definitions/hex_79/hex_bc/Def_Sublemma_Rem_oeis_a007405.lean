-- Prove2me | Definitions.hex_79.hex_bc.Def_Sublemma_Rem_oeis_a007405
-- name    : Sublemma_Rem_oeis_a007405
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:59.001362+00:00
-- url     : https://prove2.me/theorems/79bc88a4-999d-5208-8a85-4c196caa512e
-- title:
--   Helpers for oeis:a007405
-- statement:
--   Lean definitions for OEIS A007405.
--
--   Source: https://oeis.org/A007405
-- source:
--   https://oeis.org/A007405

import Mathlib

set_option autoImplicit false

open scoped BigOperators Matrix

namespace Problem

/-- The Dowling numbers with parameter 2, using Fried's recurrence (16)
after reversing the index of summation. -/
def a (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | n+1 => a n + ∑ k : Fin (n+1), (n.choose k.val : ℤ)*2^k.val*a (n-k.val)
termination_by n
decreasing_by all_goals omega

/-- The binomial matrix in Irwin's conjecture, with indices starting at zero. -/
def binomialMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.val+1<j.val then 1 else if i.val+1=j.val then -1 else
    ((n-1-j.val).choose (i.val-j.val) : ℤ)

end Problem


