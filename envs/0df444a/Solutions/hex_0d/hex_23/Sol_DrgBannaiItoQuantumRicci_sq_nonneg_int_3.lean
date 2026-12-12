-- Prove2me | solution 3 for DrgBannaiItoQuantumRicci.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:04:52.153213+00:00
-- url     : https://prove2.me/submissions/c5c41310-27c8-415b-9c54-8e4bbe75f873

theorem solution (z : Int) : z * z ≥ 0 := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : -z ≥ 0 := by omega
    have hmul : (-z) * (-z) ≥ 0 := Int.mul_nonneg hneg hneg
    have heq : (-z) * (-z) = z * z := by grind
    omega
