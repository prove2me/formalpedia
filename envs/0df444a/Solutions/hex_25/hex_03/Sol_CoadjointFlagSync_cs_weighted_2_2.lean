-- Prove2me | solution 2 for CoadjointFlagSync.cs_weighted_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:41:58.160228+00:00
-- url     : https://prove2.me/submissions/0b68cc36-d0aa-42d7-90cc-792d7f2c2e00

import Mathlib

theorem solution (D1 D2 x1 x2 : Int) :
    (D1 + D2) * (D1 * (x1 * x1) + D2 * (x2 * x2)) - (D1 * x1 + D2 * x2) * (D1 * x1 + D2 * x2)
      = D1 * D2 * ((x1 - x2) * (x1 - x2)) := by ring
