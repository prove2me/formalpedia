-- Prove2me | solution 1 for PrimePairSieve.reciprocal_batched_window_20000_30000
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T17:41:52.815448+00:00
-- url     : https://prove2.me/submissions/10210e44-d393-4892-807c-f4f3e5f83a2d

import Definitions.hex_06.hex_1c.Def_TaoFivePrimes_SingularSeries
import Theorems.hex_c1.hex_68.Thm_PrimePairSieve_reciprocal_mass_window_20000_50000
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators

theorem solution :
    ∀ z : ℝ, 20000 ≤ z → z ≤ 30000 →
      (Real.log (4 * z)) ^ 2 / (2 * TaoFivePrimes.twinPrimeConstant) /
          (1 - ((z + 1) * ((Real.log (4 * z)) ^ 2 /
            (2 * TaoFivePrimes.twinPrimeConstant)) / (16 * z ^ 2)))
        ≤ ∑ q ∈ Finset.Icc 1 ⌊z⌋₊,
          (if Squarefree q then
            ∏ p ∈ q.primeFactors, if p = 2 then (1 : ℝ) else 2 / ((p : ℝ) - 2)
          else 0) / (1 + (q : ℝ) / z) :=
  fun z hlo hhi =>
    PrimePairSieve.reciprocal_mass_window_20000_50000 z hlo (le_trans hhi (by norm_num))
