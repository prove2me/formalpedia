-- Prove2me | solution 1 for Width3Beyond3Tenths.int_mul_le_mul_nonneg_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:23:45.338833+00:00
-- url     : https://prove2.me/submissions/e1b40d0a-3e28-4b64-b506-bdd255db7aae

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := by omega
  have hp : 0 ≤ c * (b - a) := Int.mul_nonneg hc hdiff
  have heq : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega
