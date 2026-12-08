-- Prove2me | solution 1 for GraphProductCore.blowup_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:30:16.371281+00:00
-- url     : https://prove2.me/submissions/657b43e5-c8e8-4998-9119-3d6e01b0495d

theorem solution (a m : Nat) :
    (a * m) ∣ (a * m * m) :=
  Nat.dvd_mul_right (a * m) m
