-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:31:17.709118+00:00
-- url     : https://prove2.me/submissions/a2056ff2-4ffa-470e-be33-d94e2d96eb2d

theorem solution (x : Int) : x * x ≥ 0 := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : -x ≥ 0 := by omega
    have h2 : (-x) * (-x) ≥ 0 := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by grind
    omega
