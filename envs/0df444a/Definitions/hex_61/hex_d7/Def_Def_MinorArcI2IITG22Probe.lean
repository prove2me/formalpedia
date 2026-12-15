-- Prove2me | Definitions.hex_61.hex_d7.Def_Def_MinorArcI2IITG22Probe
-- name    : Def_MinorArcI2IITG22Probe
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T10:13:25.48685+00:00
-- url     : https://prove2.me/theorems/61d76799-0e0e-538d-a2e7-de2ab28a2fe5
-- statement:
--   Diagnostic trimmed Helfgott minor-arc declaration package.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_fe.hex_59.Def_TG22C3Pub
open Classical
open scoped BigOperators ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open MeasureTheory Real

namespace Helfgott
/-- [H, (4.49)]: `∑_{v ≤ V odd} Λ(v) ∑_{u ≤ U odd} μ(u) ∑_{n odd} e(αvun) η₂(vun/x)`. -/
noncomputable def typeI2 (α : AddCircle (1 : ℝ)) (x U V : ℝ) : ℂ :=
  ∑ v ∈ Finset.Icc 1 ⌊V⌋₊,
    (if Odd v then
      ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) *
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
          (if Odd u then
            ((ArithmeticFunction.moebius u : ℝ) : ℂ) *
              expSum (fun n => if Odd n then
                (((etaTwo ((((v * u) * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
                ((v * u) • α)
          else 0)
    else 0)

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

namespace ProbeTrim
theorem probe : True := by trivial
end ProbeTrim


