-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.mul_ge_mul_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:00:42.382535+00:00
-- url     : https://prove2.me/submissions/862bc98e-e69c-4802-b8d7-443fd4488dfa


theorem solution {a b c d : Int}
    (hab : a ≥ b) (hcd : c ≥ d) (hb : b ≥ 0) (hd : d ≥ 0) : a * c ≥ b * d := by
  exact Int.mul_le_mul hab hcd hd (Int.le_trans hb hab)
