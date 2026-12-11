-- Prove2me | solution 1 for AllRLorentzKKTHamming.int_pow2_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:41:32.13817+00:00
-- url     : https://prove2.me/submissions/69f39269-3e05-45d3-b136-310f74a2059d

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution (x : Int) : x ^ 2 = x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
