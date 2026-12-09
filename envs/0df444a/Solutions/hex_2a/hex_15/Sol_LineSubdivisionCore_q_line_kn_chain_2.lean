-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kn_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:48:04.345175+00:00
-- url     : https://prove2.me/submissions/bdac0529-cca1-432b-9ce4-ceaad1da8199

theorem solution (n : Nat) :
    (2 * n - 6) ∣ ((2 * n - 6) * (3 * n - 8)) :=
  Nat.dvd_mul_right (2 * n - 6) (3 * n - 8)
