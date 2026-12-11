-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.cospectral_shrikhande_vs_rook_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:58:08.104153+00:00
-- url     : https://prove2.me/submissions/45185921-d30f-448a-a203-b42f34cd2194

theorem solution :
    -- For (16, 6, 2, 2), 8*f(x) = 4*(x^2 - 2x) + 12
    let f8 (x : Int) := 4 * (x * x - 2 * x) + 12
    -- Rook K_4 x K_4 (x in {2, -1}): f = {3/2, 3}
    f8 2 = 12 ∧ f8 (-1) = 24 ∧
    -- Shrikhande (x in {1, -1, -2}): f = {1, 3, 11/2} (Wait: 12 - 4 = 8 -> 8/8 = 1!)
    f8 1 = 8 ∧ f8 (-2) = 44 ∧
    -- Strict separation: 1 < 3/2, both > 9/16!
    8 < 12 ∧ 9 < 16 := by
  decide
