-- Prove2me | Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T03:52:15.355404+00:00
-- url     : https://prove2.me/theorems/b175dd27-4698-5d4b-9fbf-f4c45e2f5d8a
-- title:
--   Arithmetic checker interface: Intervals
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.Intervals. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/Intervals.lean; Git blob b96ec66c9942a2d7b4f9fddd49ee7b1e7871520b; source SHA-256 71115acc97870113f178c8df34650df07e647bfcef97e50a0ae5700240a4d6e9; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex

/-- Closed, exact validity check. -/
def validCheck (I : RatBounds) : Bool := decide (I.lo ≤ I.hi)

/-- Negation as the existing signed interval subtraction. -/
def negate (I : RatBounds) : RatBounds := (RatBounds.point 0).sub I

/-- Reciprocal endpoints, to be used only with the strict positive guard. -/
def positiveInverse (I : RatBounds) : RatBounds := ⟨1 / I.hi, 1 / I.lo⟩

/-- Division by a positive interval, with arbitrary signed numerator. -/
def positiveDivide (I J : RatBounds) : RatBounds := I.mul (positiveInverse J)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval


