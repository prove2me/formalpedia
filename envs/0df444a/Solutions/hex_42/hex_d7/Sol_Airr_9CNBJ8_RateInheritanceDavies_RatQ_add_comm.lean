-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.add_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:32:41.384721+00:00
-- url     : https://prove2.me/submissions/3e4bc2a9-5ef8-4abf-9704-c80b0c32b4ae

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x y : RatQ) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den])
