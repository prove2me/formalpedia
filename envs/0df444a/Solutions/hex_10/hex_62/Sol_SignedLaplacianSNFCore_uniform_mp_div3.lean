-- Prove2me | solution 1 for SignedLaplacianSNFCore.uniform_mp_div3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:21:42.870114+00:00
-- url     : https://prove2.me/submissions/e61891cd-aa9e-4b9f-b716-6069ed7487a4

theorem solution (k m : Nat) :
    (k - 2) * (k - 1) * (m * m) ∣ 2 * ((k - 2) * (k - 1) * (m * m)) :=
  Nat.dvd_mul_left ((k - 2) * (k - 1) * (m * m)) 2
