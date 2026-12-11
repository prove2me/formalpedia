-- Prove2me | solution 1 for BarbaEhlichWojtas.t31_barba_n13_exact_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:52:59.377761+00:00
-- url     : https://prove2.me/submissions/22cb154b-d755-4a12-89a7-b04093274232

import Mathlib

theorem solution :
    (240 : Int) * 240 * 3 < 444 * 444 ∧ (2197 : Int) - 1753 = 444 ∧ (12 : Int) * 12 + 25 = 169 := by
  norm_num
