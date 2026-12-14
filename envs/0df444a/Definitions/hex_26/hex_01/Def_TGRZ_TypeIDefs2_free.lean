-- Prove2me | Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
-- name    : TGRZ_TypeIDefs2_free
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T07:51:31.042504+00:00
-- url     : https://prove2.me/theorems/2601e286-1840-58d0-8413-866c07220d7f
-- title:
--   Type I / I2 / II sums (gamma-free clone)
-- statement:
--   Gamma-free clone of TGRZ_TypeIDefs2: identical ebook/typeILog/typeI2book/typeIIbook but with the truncated-MinorTotalNumerics import removed. Only depends on ArcCounting + Smoothings (both gamma-free).
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory Real Finset
open ArithmeticFunction (vonMangoldt moebius)
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace Helfgott

noncomputable def ebook (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

noncomputable def typeILog (α x D : ℝ) : ℂ :=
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


