-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:32:57.872762+00:00
-- url     : https://prove2.me/submissions/d729e145-8924-4313-b869-c52cce1f7eb1

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x y : RatQ) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den); ac_rfl)
