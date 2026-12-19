-- Prove2me | Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
-- name    : HlawkaDiagonal_v1_IntervalPredicates
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-14T22:56:19.773167+00:00
-- url     : https://prove2.me/theorems/010aae48-5307-588b-a071-01155c8a086c
-- title:
--   Validity and real containment for rational intervals
-- statement:
--   Valid means the lower rational endpoint is at most the upper endpoint. Contains I x means the real number x lies between the real casts of these endpoints.
-- source:
--   Ezzeri Esa, unpublished Hlawka diagonal source at commit a44077beaa7eaa4529303f6802523f7c8b4b4755; port target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Source path HlawkaSchatten/AboveExponent/Checks/Intervals.lean; Git blob b96ec66c9942a2d7b4f9fddd49ee7b1e7871520b; SHA-256 71115acc97870113f178c8df34650df07e647bfcef97e50a0ae5700240a4d6e9. Source declarations: HlawkaSchatten.AboveExponent.Checks.RationalInterval.Valid, HlawkaSchatten.AboveExponent.Checks.RationalInterval.Contains. Namespace added under HlawkaDiagonal_v1; source types and arithmetic/proof retained.

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order

namespace HlawkaDiagonal_v1
namespace HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex

def Valid (I : RatBounds) : Prop := I.lo ≤ I.hi

/-- The real number lies between the rational endpoints. -/
def Contains (I : RatBounds) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

end HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1


