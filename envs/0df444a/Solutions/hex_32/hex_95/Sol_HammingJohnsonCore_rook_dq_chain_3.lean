-- Prove2me | solution 1 for HammingJohnsonCore.rook_dq_chain_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:33:36.89319+00:00
-- url     : https://prove2.me/submissions/f199475f-94e1-4b23-8bfe-0c4833db40a6

theorem solution (q t : Nat) :
    (q * ((2 * q - 3) * t)) ∣ (2 * q * (q * ((2 * q - 3) * t))) :=
  Nat.dvd_mul_left (q * ((2 * q - 3) * t)) (2 * q)
