-- Prove2me | solution 1 for BealCycle14.modular_genus_divisors_of_100_and_200
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:46:47.016866+00:00
-- url     : https://prove2.me/submissions/1a83a483-a5e5-40ed-b436-7255fc212cb0

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution :
    -- Exact genus values g(X_0(M)) for all 12 divisors M | 200:
    genusX0 1 = 0 ∧ genusX0 2 = 0 ∧ genusX0 4 = 0 ∧ genusX0 5 = 0 ∧
    genusX0 8 = 0 ∧ genusX0 10 = 0 ∧ genusX0 25 = 0 ∧
    genusX0 20 = 1 ∧ genusX0 40 = 3 ∧ genusX0 50 = 2 ∧
    genusX0 100 = 7 ∧ genusX0 200 = 19 ∧
    -- Exact oldspace subtractions proving dim S_2^{new}(M):
    -- M = 20: 1; M = 40: 3 - d(2)*1 = 1; M = 50: 2;
    -- M = 100: 7 - d(5)*1 - d(2)*2 = 7 - 2 - 4 = 1;
    -- M = 200: 19 - d(10)*1 - d(5)*1 - d(4)*2 - d(2)*1 = 19 - 4 - 2 - 6 - 2 = 5!
    genusX0 40 - numDivisors 2 * 1 = 1 ∧
    genusX0 100 - numDivisors 5 * 1 - numDivisors 2 * 2 = 1 ∧
    genusX0 200 - numDivisors 10 * 1 - numDivisors 5 * 1 - numDivisors 4 * 2 - numDivisors 2 * 1 = 5 ∧
    -- Total newforms across M | 100 is 1 + 2 + 1 = 4; across M | 200 is 4 + 1 + 5 = 10!
    1 + 2 + 1 = 4 ∧ 1 + 1 + 2 + 1 + 5 = 10 := by
  decide
