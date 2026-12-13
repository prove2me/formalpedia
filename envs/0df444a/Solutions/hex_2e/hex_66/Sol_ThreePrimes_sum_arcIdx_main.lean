-- Prove2me | solution 1 for ThreePrimes.sum_arcIdx_main
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:21:16.754021+00:00
-- url     : https://prove2.me/submissions/eeddc370-5b1a-422a-b9b8-5509c9a05649

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution (N P : ℕ) :
    ∑ x ∈ arcIdx P, cq x.1 ^ 3 * e (-(N * ((x.2 : ℝ) / x.1))) =
      ∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ)) := by
  rw [arcIdx, sum_sigma]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [ram, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  congr 2
  push_cast
  ring
