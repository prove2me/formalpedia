-- Prove2me | solution 3 for DrgBannaiItoQuantumRicci.mul_ge_mul_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:05:24.256336+00:00
-- url     : https://prove2.me/submissions/b3477295-b525-4f32-85af-36501d38ad71

theorem solution {a b c d : Int}
    (hab : a ≥ b) (hcd : c ≥ d) (hb : b ≥ 0) (hd : d ≥ 0) : a * c ≥ b * d := by
  have h1 : (a - b) * c ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h2 : b * (c - d) ≥ 0 := Int.mul_nonneg hb (by omega)
  have heq : a * c - b * d = (a - b) * c + b * (c - d) := by grind
  omega
