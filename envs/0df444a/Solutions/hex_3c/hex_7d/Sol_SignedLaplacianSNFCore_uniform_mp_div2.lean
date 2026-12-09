-- Prove2me | solution 1 for SignedLaplacianSNFCore.uniform_mp_div2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:21:26.283187+00:00
-- url     : https://prove2.me/submissions/c48f475c-ba9d-4c8f-a799-8c5421ec9c36

theorem solution (k m : Nat) : (k - 1) * m ∣ (k - 1) * m * m :=
  Nat.dvd_mul_right ((k - 1) * m) m
