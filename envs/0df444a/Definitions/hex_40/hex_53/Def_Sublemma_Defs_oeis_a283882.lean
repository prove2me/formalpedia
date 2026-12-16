-- Prove2me | Definitions.hex_40.hex_53.Def_Sublemma_Defs_oeis_a283882
-- name    : Sublemma_Defs_oeis_a283882
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:26.545278+00:00
-- url     : https://prove2.me/theorems/40538548-90a0-5976-bb5c-52092cab55b7
-- title:
--   Definitions for A283882 and a negative predicted term
-- statement:
--   Supporting definitions for A283882 and a negative predicted term.
-- source:
--   https://oeis.org/A283882

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert

set_option autoImplicit false

namespace Sublemma.Defs.oeis_a283882
namespace Problem

def aux : ℕ → ℤ → ℤ
  | 0, m => max 0 (m + 67)
  | f + 1, m =>
      if m ≤ 0 then max 0 (m + 67)
      else aux f (m - aux f (m - 1)) + aux f (m - aux f (m - 2))

def a (n : ℕ) : ℤ := aux n (n : ℤ)

end Problem

open Problem
end Sublemma.Defs.oeis_a283882


