-- Prove2me | solution 1 for Width3Beyond3Tenths.thm33_regime3_stem_monotone_all_s
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:28:44.746477+00:00
-- url     : https://prove2.me/submissions/601c88b0-048f-4b0a-9271-f65ad06173d0

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution
    (s g1 zy : Int) (hs : 1 ≤ s) (hg : zy ≤ g1) :
    2 * g1 - zy ≤ (s + 1) * g1 - s * zy := by
  have h1 : 0 ≤ (s - 1) * (g1 - zy) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (s - 1) * (g1 - zy) = s * g1 - s * zy - g1 + zy := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.one_mul]; omega
  have e2 : (s + 1) * g1 = s * g1 + g1 := by rw [Int.add_mul, Int.one_mul]
  omega
