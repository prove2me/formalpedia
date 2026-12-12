-- Prove2me | solution 1 for Helfgott.ramare_moebius_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T05:00:17.443584+00:00
-- url     : https://prove2.me/submissions/86832e51-7690-4e16-8e42-3621ba40aabe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_a7.hex_d6.Thm_Helfgott_ramare_moebius_gap

open Finset
open scoped ArithmeticFunction.Moebius

set_option maxHeartbeats 0

theorem solution (x : ℝ) (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by
  exact Helfgott.ramare_moebius_gap x hx
