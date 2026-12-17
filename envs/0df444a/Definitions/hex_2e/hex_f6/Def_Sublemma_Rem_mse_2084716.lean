-- Prove2me | Definitions.hex_2e.hex_f6.Def_Sublemma_Rem_mse_2084716
-- name    : Sublemma_Rem_mse_2084716
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:47.422386+00:00
-- url     : https://prove2.me/theorems/2ef66fc7-69a8-5f2b-a9c8-f14f9d379a35
-- title:
--   Helpers for mse:2084716
-- statement:
--   Lean definitions for Termwise formulas for the two hypergeometric series at k = 3.
--
--   Source: https://math.stackexchange.com/questions/2084716
-- source:
--   https://math.stackexchange.com/questions/2084716

import Mathlib

set_option autoImplicit false

namespace Problem

def aTerm : ℕ → ℚ
  | 0 => 1
  | n+1 => aTerm n * (((n : ℚ)+1) * (n+1/2) / ((n+4/3)*(n+5/3))) * (4/27)

def bTerm : ℕ → ℚ
  | 0 => 1
  | n+1 => bTerm n * (((n : ℚ)+1) * (n+3/2) / ((n+4/3)*(n+5/3))) * (4/27)

end Problem


