-- Prove2me | solution 2 for BarbaEhlichWojtas.t31_barba_n13_exact_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:55:27.278987+00:00
-- url     : https://prove2.me/submissions/94c2c8dd-48e3-41d0-8915-a283c40a9450

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- ||Q_13||_1 = 5 + 24 sqrt(3) < 13 sqrt(13)
    -- Square: 25 + 1728 + 240 sqrt(3) = 1753 + 240 sqrt(3) vs 2197 <=> 240 sqrt(3) < 444 <=> 57600*3 = 172800 < 197136 = 444^2
    (240 : Int) * 240 * 3 < 444 * 444 ∧ (2197 : Int) - 1753 = 444 ∧ (12 : Int) * 12 + 25 = 169 := by
  decide
