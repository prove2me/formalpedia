-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.paley_cofactor_exp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:56:27.442772+00:00
-- url     : https://prove2.me/submissions/b37ddba1-0721-4659-ab04-90329f899910

theorem solution (k : Nat) (hk : k ≥ 1) :
    (2 * k - 1) + 1 = 2 * k := by
  omega
