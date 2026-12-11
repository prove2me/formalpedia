-- Prove2me | solution 1 for SunflowerBehrendV2.IntVec.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:51:50.91458+00:00
-- url     : https://prove2.me/submissions/585e4289-c7f1-41e4-a49b-2c9efc9c7049

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
      have : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := by
        simp [Int.negSucc_mul_negSucc]
      rw [this]
      exact Int.natCast_nonneg _
