-- Prove2me | solution 2 for NDLEnergy.cert_phase_transition_and_finite_n_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:05:19.769288+00:00
-- url     : https://prove2.me/submissions/1a34d5cd-45e6-4d53-b655-0d0d57acd57f

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution :
    (1 + 1) ^ 2 < 8 * 1 ∧
    (2 + 1) ^ 2 < 8 * 2 ∧
    (3 + 1) ^ 2 < 8 * 3 ∧
    (4 + 1) ^ 2 < 8 * 4 ∧
    (5 + 1) ^ 2 < 8 * 5 ∧
    (6 + 1) ^ 2 > 8 * 6 ∧
    -- P_3: transmissions (3, 2, 3), E2 = 2*(1/6 + 1/6 + 4/9) = 14/9 < 2
    14 < 2 * 9 ∧
    -- C_4: transmission 4, E2 = 4*(1+1+4)/16 = 3/2 <= 9/8 + 2*4/9 = 145/72
    3 * 72 ≤ 2 * 145 ∧
    -- C_5: transmission 6, E2 = 5*(1+1+4+4)/36 = 25/18 <= 9/8 + 2*5/16 = 7/4
    25 * 4 ≤ 18 * 7 ∧
    -- P_5: E2 = 5206/3675 < 2
    5206 < 2 * 3675 := by
  decide
