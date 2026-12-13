-- Prove2me | solution 3 for Helfgott.ramare_moebius_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T06:01:16.54356+00:00
-- url     : https://prove2.me/submissions/e6a271d2-f1b3-420a-b66c-c20d6e8e25ff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_30.hex_f7.Thm_Helfgott_ramareMoebius_small_book
import Theorems.hex_c2.hex_6c.Thm_Helfgott_ramareMoebius_large_book

/-! Splitting at the end of the verified range 6·10^5 (the reach of hypothesis (m)
in Helfgott's note `mobius003.tex`): the lower part is finite verification, the
upper part comes from Mertens' bound plus the explicit psi estimate. -/

open Finset
open scoped ArithmeticFunction.Moebius

theorem solution (x : ℝ) (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by
  by_cases h : x ≤ (600000 : ℝ)
  · exact Helfgott.ramareMoebius_small_book x hx h
  · exact Helfgott.ramareMoebius_large_book x hx (by linarith)
