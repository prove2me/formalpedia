-- Prove2me | solution 2 for QuantumMorphogenesis.mul_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:17:30.558512+00:00
-- url     : https://prove2.me/submissions/d028ab97-bf8f-48bb-8239-ed2a7a34dccc

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
