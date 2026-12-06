-- Prove2me | Definitions.hex_d8.hex_0b.Def_SscParameters
-- name    : SscParameters
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:53.187319+00:00
-- url     : https://prove2.me/theorems/d80bdc3f-5f13-55e6-af23-dd0ad90c3f2e
-- title:
--   Integer parameters of the contraction recursion
-- statement:
--   The leaf threshold uses ceiling division by the integer square root of the logarithmic size. The taper widths and cumulative packet dimensions use the source's fixed denominator and depth-dependent floors.

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Sqrt

namespace Ssc.D1

/-- Reciprocal of epsilon in the contraction recursion. -/
abbrev taperDenominator : ℕ := 131072

def phaseWidth (logSize depth : ℕ) : ℕ := logSize/(taperDenominator*2^depth)
def packetLogSize (logSize depth : ℕ) : ℕ := 2*(Finset.range (depth+1)).sum (phaseWidth logSize)
def leafThreshold (s logSize : ℕ) : ℕ := s ⌈/⌉ logSize.sqrt

end Ssc.D1


