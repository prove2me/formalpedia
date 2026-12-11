-- Prove2me | solution 2 for ExactSignedHermitianBrouwer.cert_conference_strictly_suboptimal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:08:42.568716+00:00
-- url     : https://prove2.me/submissions/34a90315-8fb7-4027-8778-58f72d5629f4

theorem solution :
    ((3 : Nat) ^ 3 * 128 < 27 * 8 ^ 3) ∧
    ((3 : Nat) * 8 = 24) ∧
    ((1 : Nat) < 2) := by
  decide
