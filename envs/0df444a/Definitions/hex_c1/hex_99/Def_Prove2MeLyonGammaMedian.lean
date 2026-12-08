-- Prove2me | Definitions.hex_c1.hex_99.Def_Prove2MeLyonGammaMedian
-- name    : Prove2MeLyonGammaMedian
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:44.977501+00:00
-- url     : https://prove2.me/theorems/c1998be1-104e-5cbd-8d76-2e23a1197684
-- title:
--   Lyon’s strict monotonicity conjecture for the scaled gamma median — definitions
-- statement:
--   The cumulative distribution is the integral of t^(a−1) exp(−t) from zero to x, divided by the real gamma function, which gives the unit-scale law. Its positive median is where this cumulative distribution equals one half.
-- source:
--   Richard F. Lyon, Tight bounds for the median of a gamma distribution, 2023; also arXiv:2611.14429v1, §3, https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0288601

import Mathlib

namespace Prove2MeLyonGammaMedian

open MeasureTheory

noncomputable def cdf (a x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, t^(a-1)*Real.exp (-t))/Real.Gamma a

def Median (a m : ℝ) : Prop := 0 < m ∧ cdf a m=1/2

end Prove2MeLyonGammaMedian


