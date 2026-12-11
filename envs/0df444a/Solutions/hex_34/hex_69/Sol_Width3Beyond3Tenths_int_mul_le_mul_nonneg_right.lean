-- Prove2me | solution 1 for Width3Beyond3Tenths.int_mul_le_mul_nonneg_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:23:56.841424+00:00
-- url     : https://prove2.me/submissions/6c323e39-ca50-48df-a549-ae766e3e2978

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  have hdiff : 0 ≤ b - a := by omega
  have hp : 0 ≤ (b - a) * c := Int.mul_nonneg hdiff hc
  have heq : (b - a) * c = b * c - a * c := Int.sub_mul b a c
  omega
