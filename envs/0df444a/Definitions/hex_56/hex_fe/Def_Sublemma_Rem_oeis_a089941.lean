-- Prove2me | Definitions.hex_56.hex_fe.Def_Sublemma_Rem_oeis_a089941
-- name    : Sublemma_Rem_oeis_a089941
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:28.103757+00:00
-- url     : https://prove2.me/theorems/56fedd11-dbfb-5981-a4fb-77dadc75e823
-- title:
--   Helpers for oeis:a089941
-- statement:
--   Lean definitions for Mathar's recurrence for the row sums of A089940.
--
--   Source: https://oeis.org/A089941
-- source:
--   https://oeis.org/A089941

import Mathlib

set_option autoImplicit false

namespace Problem

def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), (Nat.choose (n+k) ((n-k)/2) : ℤ)

end Problem


