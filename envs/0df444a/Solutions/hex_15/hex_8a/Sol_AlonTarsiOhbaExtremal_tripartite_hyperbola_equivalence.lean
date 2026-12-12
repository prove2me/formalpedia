-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.tripartite_hyperbola_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:49:43.732383+00:00
-- url     : https://prove2.me/submissions/966a4477-8674-4076-8366-b191c7565288

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (a b c D0 : Int)
    (hD : 3 * D0 = a * b + a * c + b * c + 3) :
    (b * c + 1 ≤ 2 * D0) ↔ ((b - 2 * a) * (c - 2 * a) ≤ 4 * (a * a) + 3) := by
  have hid : (b - 2 * a) * (c - 2 * a) = b * c - 2 * (a * b) - 2 * (a * c) + 4 * (a * a) := by
    rw [Int.sub_mul b (2 * a) (c - 2 * a), Int.mul_sub b c (2 * a), Int.mul_sub (2 * a) c (2 * a)]
    have e1 : b * (2 * a) = 2 * (a * b) := by
      rw [Int.mul_comm b (2 * a), Int.mul_assoc 2 a b]
    have e2 : 2 * a * c = 2 * (a * c) := Int.mul_assoc 2 a c
    have e3 : 2 * a * (2 * a) = 4 * (a * a) := by
      rw [Int.mul_assoc 2 a (2 * a), ← Int.mul_assoc a 2 a, Int.mul_comm a 2,
          Int.mul_assoc 2 a a, ← Int.mul_assoc 2 2 (a * a)]
      rfl
    rw [e1, e2, e3]
    omega
  rw [hid]
  exact ⟨by omega, by omega⟩
