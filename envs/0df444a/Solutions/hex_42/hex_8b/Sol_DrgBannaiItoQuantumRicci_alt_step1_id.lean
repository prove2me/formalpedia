-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.alt_step1_id
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:45.740537+00:00
-- url     : https://prove2.me/submissions/4d717fa8-f5d4-49f2-9e6e-ab751fdafb51


theorem solution (q X : Int) :
    (2 * (q * q * (q * q + 1)) - 4) * ((q * q * X - 1) * (q * X - 1))
      - (q * q * (q * q + 1) - 2) * ((2 * q * q * q - 3) * (X * X))
      = (q * q * (q * q + 1) - 2) * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X)) := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
