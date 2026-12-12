-- Prove2me | solution 1 for Immanant2QuotientRG.nonpos_of_isNonposInt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:11:49.532135+00:00
-- url     : https://prove2.me/submissions/2c7e6686-b97c-4402-9c94-a5a7a0051d82

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (c : Int) (h : isNonposInt c = true) : c ≤ 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => decide
    | succ k => cases h
  | negSucc n => exact Int.le_of_lt (Int.negSucc_lt_zero n)
