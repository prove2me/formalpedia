-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.mul_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:31:45.630336+00:00
-- url     : https://prove2.me/submissions/a130c7bf-d644-4d36-ba4e-25a05a85dd42

theorem solution {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 := by
  have h : (a - 1) * (b - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have heq : a * b = (a - 1) * (b - 1) + a + b - 1 := by grind
  omega
