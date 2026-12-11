-- Prove2me | solution 3 for CoadjointFlagSync.quantitative_strict_saddle_sq_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:50:05.328649+00:00
-- url     : https://prove2.me/submissions/074f733f-cec8-4d30-8230-1d0a5b5cd48b

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_19.hex_b1.Thm_CoadjointFlagSync_sq_nonneg
import Theorems.hex_a4.hex_e5.Thm_CoadjointFlagSync_three_sq_sum

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (a b c : Int) :
    (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by
  have hd := three_sq_sum a b c
  have h1 := sq_nonneg (a - b)
  have h2 := sq_nonneg (a - c)
  have h3 := sq_nonneg (b - c)
  omega
