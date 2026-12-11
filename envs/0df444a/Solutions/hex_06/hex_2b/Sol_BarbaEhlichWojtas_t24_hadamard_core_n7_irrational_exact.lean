-- Prove2me | solution 1 for BarbaEhlichWojtas.t24_hadamard_core_n7_irrational_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:53:41.86282+00:00
-- url     : https://prove2.me/submissions/02655513-3bb8-491a-a543-65b665cba508

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- s=2 (N=7): ||O_7^*||_4^4 = (76 - 12 sqrt(2)) / 49
    -- In Q(sqrt(2)), numerator = 2*3*(2sqrt(2)-1)^4 + 2*(3+sqrt(2))^4:
    -- (2sqrt(2)-1)^2 = 9 - 4sqrt(2) -> ^4 = 113 - 72sqrt(2) -> *6 = 678 - 432sqrt(2)
    -- (3+sqrt(2))^2 = 11 + 6sqrt(2) -> ^4 = 193 + 132sqrt(2) -> *2 = 386 + 264sqrt(2)
    -- Sum = 1064 - 168 sqrt(2) = 14 * (76 - 12 sqrt(2)), divided by 2 * 343 = 686 = 14 * 49!
    (6 : Int) * 113 + 2 * 193 = 14 * 76 ∧
    (6 : Int) * (-72) + 2 * 132 = 14 * (-12) ∧
    (2 : Int) * 343 = 14 * 49 ∧
    (76 : Int) - 12 * 1 > 49 ∧
    (76 - 49) * (76 - 49) > 12 * 12 * 2 := by
  decide
