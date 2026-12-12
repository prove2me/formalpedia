-- Prove2me | solution 2 for Helfgott.ramare_moebius_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T06:20:52.15184+00:00
-- url     : https://prove2.me/submissions/24aa4ee2-f3a1-4aea-b7ea-a18734a05d7e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e2.hex_8e.Def_TernaryGoldbach_PlattGRH
import Definitions.hex_1a.hex_73.Def_V2T44_RamareMoebiusDef
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_ff.hex_55.Thm_Helfgott_ramareMoebius_of_plattGRH_book

open Finset
open scoped ArithmeticFunction.Moebius

theorem solution (x : ℝ) (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by
  exact Helfgott.ramareMoebius_of_plattGRH_book
    WeakGoldbach.platt_grh_verification x hx
