-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kn_chain_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:48:15.808107+00:00
-- url     : https://prove2.me/submissions/eaf6e51b-6b84-43d7-82ea-df914c0a1886

theorem solution (n : Nat) :
    ((2 * n - 6) * (3 * n - 8)) ∣ ((n - 2) * ((2 * n - 6) * (3 * n - 8))) :=
  Nat.dvd_mul_left ((2 * n - 6) * (3 * n - 8)) (n - 2)
