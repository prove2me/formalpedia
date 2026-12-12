-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.mod3_complementary_ray_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:52:48.670841+00:00
-- url     : https://prove2.me/submissions/a37e8db5-7e9a-42c4-a85c-3c368a9f54a6

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (a b c : Nat)
    (hsum : (a + b) % 3 = 0) (ha : a % 3 ≠ 0) :
    ((a * b + 1) + (a * c + 1) + (b * c + 1)) % 3 = 2 := by
  have hdist : (a * b + 1) + (a * c + 1) + (b * c + 1) = a * b + (a + b) * c + 3 := by
    rw [Nat.add_mul]
    omega
  rw [hdist]
  have habc : ((a + b) * c) % 3 = 0 := by
    rw [Nat.mul_mod, hsum]
    simp
  have hab : (a * b) % 3 = 2 := by
    rw [Nat.mul_mod]
    have hra : a % 3 = 1 ∨ a % 3 = 2 := by omega
    cases hra with
    | inl h1 =>
      have hrb : b % 3 = 2 := by omega
      rw [h1, hrb]
    | inr h2 =>
      have hrb : b % 3 = 1 := by omega
      rw [h2, hrb]
  omega
