-- Prove2me | solution 1 for NonPerronKyFan.cert_nonperron_three_tier_and_mohar_gaps
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:38:24.990625+00:00
-- url     : https://prove2.me/submissions/975b9aef-7db1-4812-9c8c-02202e53a740

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution :
    -- (1) k = 3 non-Perron disk-Hermitian 3-tier: 2/3 < (1+sqrt(3))/4 < (1+sqrt(10))/6 < sqrt(2)/2
    --     and exact n=8 complex SIC gap: 2*sqrt(3) > 10/3 <=> 108 > 100
    (5 * 5 < 3 * 3 * 3) ∧
    (100 < 108) ∧
    (4320 < 4356) ∧
    (1 + 2 * 10 < 36) ∧
    -- (2) k = 4 non-Perron disk-Hermitian 3-tier: (1+sqrt(5))/4 < 5/6 < (1+2*sqrt(14))/10 < sqrt(3)/2
    --     and exact n=9 complex Hesse gap: 9/2 > ((1+sqrt(5))/4)*9 - 3 <=> 21/4 > 9*sqrt(5)/4 <=> 441 > 405
    (405 < 441) ∧
    (22 * 22 < 3 * 3 * 4 * 14) ∧
    (4 * 4 * 14 < 18 * 18) ∧
    -- (3) Strict Mohar improvement at k = 2, 3, 4, 7, 8:
    --     k=2: 7/6 < (1+sqrt(2))/2 <=> 4/3 < sqrt(2) <=> 16 < 18
    --     k=3: (3+sqrt(5))/4 < (1+sqrt(3))/2 <=> 1+sqrt(5) < 2*sqrt(3) <=> 6+2*sqrt(5) < 12 <=> 20 < 36
    --     k=7: 7/4 < (1+sqrt(7))/2 <=> 5/2 < sqrt(7) <=> 25 < 28
    (16 < 18) ∧
    (20 < 36) ∧
    (25 < 28) ∧
    -- (4) Non-Perron Nordhaus-Gaddum strictly beats naive sum C_R(k-1) at k = 3, 4, 8:
    --     k=3: sqrt(2/2) = 1 < 4/3; k=4: sqrt(3/2) < (1+sqrt(5))/2; k=8: sqrt(7/2) < 5/2 (14 < 25)
    (9 < 16) ∧
    (6 < 10) ∧
    (14 < 25) := by
  decide
