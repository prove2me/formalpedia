-- Prove2me | solution 1 for SignedLaplacianSNFCore.uniform_mp_div1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:21:09.694285+00:00
-- url     : https://prove2.me/submissions/26240778-18cf-4f36-91a1-e02606639337

theorem solution (k m : Nat) : (k - 1) ∣ (k - 1) * m :=
  Nat.dvd_mul_right (k - 1) m
