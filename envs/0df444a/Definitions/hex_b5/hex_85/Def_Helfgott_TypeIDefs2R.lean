-- Prove2me | Definitions.hex_b5.hex_85.Def_Helfgott_TypeIDefs2R
-- name    : Helfgott_TypeIDefs2R
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T14:28:57.34957+00:00
-- url     : https://prove2.me/theorems/b5856878-0496-591e-bd07-685555cb87e4
-- title:
--   Real-frequency Type I/II sums, renamed copy (avoids the shared `typeILog` clash)
-- statement:
--   Renamed copy of `TGRZ_TypeIDefs2`: `ebook`, `typeILogbook`, `typeI2book`, `typeIIbook` on real frequencies. The inner `typeILog` was renamed to `typeILogbook` so this module can be co-imported with `Helfgott_MinorArcTypeSums` (which also declares `Helfgott.typeILog`).
-- source:
--   calr3/ternary-goldbach MinorArcs/TypeI.lean; rename to resolve the `typeILog` namespace clash on Prove2Me

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory Real Finset
open ArithmeticFunction (vonMangoldt moebius)
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace Helfgott

noncomputable def ebook (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

noncomputable def typeILogbook (α x D : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊D⌋₊, if Odd m then (μ m : ℂ) *
    ∑ n ∈ Icc 1 ⌊x⌋₊,
      (if Odd n then (Real.log n : ℂ) * ebook (α * m * n) * (etaTwo (m * n / x) : ℂ) else 0) else 0

noncomputable def typeI2book (α x U V : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 ⌊V⌋₊, if Odd v then (Λ v : ℂ) *
    ∑ u ∈ Icc 1 ⌊U⌋₊, (if Odd u then (μ u : ℂ) *
      ∑ n ∈ Icc 1 ⌊x⌋₊,
        (if Odd n then ebook (α * v * u * n) * (etaTwo (v * u * n / x) : ℂ) else 0) else 0) else 0

noncomputable def typeIIbook (α x : ℝ) (U V : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, if Odd m then (∑ d ∈ m.divisors.filter (U < ·), (μ d : ℂ)) *
    ∑ n ∈ Icc 1 ⌊x⌋₊, (if Odd n ∧ V < n then (Λ n : ℂ) * ebook (α * m * n) *
      (etaTwo (m * n / x) : ℂ) else 0) else 0

end Helfgott


