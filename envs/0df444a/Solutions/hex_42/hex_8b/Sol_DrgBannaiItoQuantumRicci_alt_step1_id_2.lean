-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.alt_step1_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:27:13.742765+00:00
-- url     : https://prove2.me/submissions/5ae26acc-96f5-4e9a-9be8-9af9e0f808f4

theorem solution (q X : Int) :
    (2 * (q * q * (q * q + 1)) - 4) * ((q * q * X - 1) * (q * X - 1))
      - (q * q * (q * q + 1) - 2) * ((2 * q * q * q - 3) * (X * X))
      = (q * q * (q * q + 1) - 2) * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X)) := by
  grind
