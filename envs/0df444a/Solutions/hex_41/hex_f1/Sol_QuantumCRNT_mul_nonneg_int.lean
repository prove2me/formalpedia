-- Prove2me | solution 1 for QuantumCRNT.mul_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:35:11.795032+00:00
-- url     : https://prove2.me/submissions/6b5ca6b1-938b-4de9-854f-fcfe597c570f

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
