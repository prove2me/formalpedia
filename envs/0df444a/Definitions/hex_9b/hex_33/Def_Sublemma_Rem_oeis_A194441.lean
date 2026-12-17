-- Prove2me | Definitions.hex_9b.hex_33.Def_Sublemma_Rem_oeis_A194441
-- name    : Sublemma_Rem_oeis_A194441
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:05.45787+00:00
-- url     : https://prove2.me/theorems/9b33823e-35c4-5af9-a795-e8dd8b09da46
-- title:
--   Helpers for oeis:A194441
-- statement:
--   Lean definitions for Sublemma.OEIS.oeis_a194441.
--
--   Source: https://oeis.org/A194441
-- source:
--   https://oeis.org/A194441

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Listed terms of A194441 for n = 0..68. -/
def a (n : ℕ) : ℕ :=
  ([0,1,2,4,4,4,4,8,8,4,4,8,12,16,8,16,16,4,4,8,12,16,16,24,26,24,12,20,28,40,20,32,32,4,4,8,12,16,16,24,26,24,20,32,40,64,40,48,54,40,12,20,32,48,48,64,70,76,30,44,64,88,44,64,64,4,4,8,12] : List ℕ).getD n 0

end Problem


