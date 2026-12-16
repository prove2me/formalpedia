-- Prove2me | Definitions.hex_38.hex_22.Def_Sublemma_Defs_oeis_a263326
-- name    : Sublemma_Defs_oeis_a263326
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:25.812375+00:00
-- url     : https://prove2.me/theorems/382294e5-e494-51d1-9646-98fc2432edc2
-- title:
--   Definitions for A263326 and a collision of shifted divisor sums
-- statement:
--   Supporting definitions for A263326 and a collision of shifted divisor sums.
-- source:
--   https://oeis.org/A263326

import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.Defs.oeis_a263326
namespace Problem

def shiftedDivisorSum (k s n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + k) ^ s

end Problem

open Problem
end Sublemma.Defs.oeis_a263326


