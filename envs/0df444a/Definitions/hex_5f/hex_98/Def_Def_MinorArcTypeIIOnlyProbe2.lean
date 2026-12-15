-- Prove2me | Definitions.hex_5f.hex_98.Def_Def_MinorArcTypeIIOnlyProbe2
-- name    : Def_MinorArcTypeIIOnlyProbe2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T10:12:34.278098+00:00
-- url     : https://prove2.me/theorems/5f985eef-f667-53a4-a5c2-0c6d98ff8792
-- statement:
--   Diagnostic package defining only the AddCircle typeII sum alongside the TG C3Pub chain.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_fe.hex_59.Def_TG22C3Pub
open Classical
open scoped BigOperators ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open MeasureTheory Real

namespace Helfgott
/-- [H, (3.9), (5.1)] with `v = 2`:
`∑_{m odd} (∑_{d > U, d | m} μ(d)) ∑_{n > V odd} Λ(n) e(αmn) η₂(mn/x)`. -/
noncomputable def typeII (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
    (if Odd m then
      (∑ d ∈ m.divisors.filter (U < ·), ((ArithmeticFunction.moebius d : ℝ) : ℂ)) *
        expSum (fun n => if Odd n ∧ V < n then
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
          ((m : ℕ) • α)
    else 0)
end Helfgott

namespace ProbeTypeIIOnlyTG22
theorem probe : True := by trivial
end ProbeTypeIIOnlyTG22


