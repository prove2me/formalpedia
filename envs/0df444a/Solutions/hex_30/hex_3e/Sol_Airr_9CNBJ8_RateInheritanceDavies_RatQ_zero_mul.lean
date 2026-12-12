-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.zero_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:34:04.799522+00:00
-- url     : https://prove2.me/submissions/add028e5-5329-4a48-9dd0-983d09304ae9

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x : RatQ) : 0 * x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (0 * a.num) * 1 = 0 * (1 * a.den); simp)
