-- Prove2me | solution 1 for PiPower.large_prime_of_good_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:05:16.052137+00:00
-- url     : https://prove2.me/submissions/8771ea33-c464-41bf-b66a-08cebf5b6c17

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_87.hex_bf.Thm_PiPower_large_prime_of_approximation

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (B : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-(2 : ℝ)) →
      ∃ r ∈ q.primeFactors, B < r := by
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using large_prime_of_approximation B 1 (by norm_num)
