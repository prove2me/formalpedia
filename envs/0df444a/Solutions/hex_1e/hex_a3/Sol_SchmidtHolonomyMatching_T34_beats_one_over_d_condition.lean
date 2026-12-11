-- Prove2me | solution 1 for SchmidtHolonomyMatching.T34_beats_one_over_d_condition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:40:08.414159+00:00
-- url     : https://prove2.me/submissions/140ecf62-d88b-4750-a2cd-0815aa5cbb89

import Mathlib.Tactic

theorem solution (p q d Delta : Int)
    (hcond : p * Delta < q * (d - 1)) :
    q + p * Delta < q * d := by nlinarith
