-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:55:40.263272+00:00
-- url     : https://prove2.me/submissions/f870ce30-bc30-4e38-bc62-2f3150dc27df

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem solution :
    -- C_21^4: g_AB = 3, mu = 7, Lambda = 84
    (Nat.gcd 21 4 = 1 ∧ Nat.gcd 21 12 = 3 ∧ Nat.gcd 21 9 = 3 ∧ Nat.gcd 3 3 = 3 ∧
     21 / 3 = 7 ∧ layerSum 21 4 3 = 36 ∧ 7 * (36 / 3) = 84) ∧
    -- C_24^4: g_k = 4, g_AB = 3, mu = 2, gcd(g_k, mu) = 2 > 1, Lambda = 30
    (Nat.gcd 24 4 = 4 ∧ Nat.gcd 24 12 = 12 ∧ Nat.gcd 24 9 = 3 ∧ Nat.gcd 12 3 = 3 ∧
     24 / 12 = 2 ∧ layerSum 24 4 3 = 45 ∧ 2 * (45 / 3) = 30) ∧
    -- C_36^5: g_AB = 4, mu = 9, Lambda = 180
    (Nat.gcd 36 5 = 1 ∧ Nat.gcd 36 20 = 4 ∧ Nat.gcd 36 16 = 4 ∧ 36 / 4 = 9 ∧
     layerSum 36 5 4 = 80 ∧ 9 * (80 / 4) = 180) ∧
    -- C_36^15: L = 12 != g_A = 6, mu = 3, Lambda = 30
    (Nat.gcd 36 15 = 3 ∧ Nat.gcd 36 30 = 6 ∧ Nat.gcd 36 16 = 4 ∧ Nat.gcd 6 4 = 2 ∧
     36 / 12 = 3 ∧ layerSum 36 15 2 = 40 ∧ 3 * (40 * 2 / (2 * 4)) = 30) ∧
    -- Simultaneous C_105^10: D/q = 2 (mult 4), mu = 7 (mult 1), merged -> (2^3, 14, 756)
    (Nat.gcd 105 10 = 5 ∧ Nat.gcd 105 60 = 15 ∧ Nat.gcd 105 51 = 3 ∧ Nat.gcd 15 3 = 3 ∧
     6 / 3 = 2 ∧ 105 / 15 = 7 ∧ Nat.gcd 2 7 = 1 ∧ layerSum 105 10 6 = 324 ∧ 7 * (324 / 3) = 756) ∧
    -- Simultaneous C_114^10: D/q = 2 (mult 1), mu = 19 (mult 1), merged -> (38, 2394)
    (Nat.gcd 114 10 = 2 ∧ Nat.gcd 114 60 = 6 ∧ Nat.gcd 114 51 = 3 ∧ Nat.gcd 6 3 = 3 ∧
     6 / 3 = 2 ∧ 114 / 6 = 19 ∧ Nat.gcd 2 19 = 1 ∧ layerSum 114 10 6 = 378 ∧ 19 * (378 / 3) = 2394) := by
  decide
