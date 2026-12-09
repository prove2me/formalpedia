-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.paley_snf_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:56:10.5187+00:00
-- url     : https://prove2.me/submissions/c7b6714d-5066-4749-b913-f9cbeacd462d

theorem solution (k : Nat) (hk : k ≥ 1) :
    (2 * k + 1) + (2 * k - 1) + 1 = 4 * k + 1 := by
  omega
