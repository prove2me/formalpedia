-- Prove2me | solution 1 for UnitaryMultFiniteFree.int_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:13:17.343376+00:00
-- url     : https://prove2.me/submissions/4126195e-3ce9-4756-a0a6-2bb6147df6b3

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
