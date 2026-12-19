-- Prove2me | Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T03:52:28.638478+00:00
-- url     : https://prove2.me/theorems/d0104774-13f4-5417-8238-1ac792c5d1a1
-- title:
--   Arithmetic checker interface: Powers
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.Powers. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/Powers.lean; Git blob f72ab059a3da71039168cbc53949507e99096b7c; source SHA-256 0af78c1f90ebf7607f77015c1a6075afd88369f18753568bfe08cbfd113e4463; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval

/-- Every domain and order guard belongs to the exact closed fence. -/
def rootFence (I : RatBounds) (m n : ℕ) (L U : ℚ) : Bool :=
  decide (I.lo ≤ I.hi ∧ 0 ≤ I.lo ∧ 0 < n ∧ 0 ≤ L ∧ L ≤ U ∧
    L ^ n ≤ I.lo ^ m ∧ I.hi ^ m ≤ U ^ n)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower


