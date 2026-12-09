-- Prove2me | solution 1 for QuantumDivergenceSynchronization.mul_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:40:26.406942+00:00
-- url     : https://prove2.me/submissions/66f361e2-387e-4826-8437-286dcada1244

theorem solution (a b : Int) (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
