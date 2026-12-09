-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kdd_chain_top
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:49:56.520013+00:00
-- url     : https://prove2.me/submissions/e8035053-50d1-4704-b404-4408518ed201

theorem solution (d : Nat) :
    ((2 * d - 4) * (3 * d - 4)) ∣ (2 * (d - 1) * ((2 * d - 4) * (3 * d - 4))) :=
  Nat.dvd_mul_left ((2 * d - 4) * (3 * d - 4)) (2 * (d - 1))
