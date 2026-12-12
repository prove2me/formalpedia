-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.double_odd_dixon_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:53:05.340019+00:00
-- url     : https://prove2.me/submissions/25c87840-b728-4775-a2b6-8428dec57796

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (a b c : Int) :
    (2 * a + 1) * (b + c + 1) + (2 * b + 1) * (a + c + 1) - (2 * c + 1) * (a + b + 1) =
    (2 * a + 1) * (2 * b + 1) := by
  have e1 : (2 * a + 1) * (b + c + 1) = 2 * (a * b) + 2 * (a * c) + 2 * a + b + c + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
        Int.mul_assoc 2 a b, Int.mul_assoc 2 a c]
    omega
  have e2 : (2 * b + 1) * (a + c + 1) = 2 * (a * b) + 2 * (b * c) + 2 * b + a + c + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
        Int.mul_assoc 2 b a, Int.mul_comm b a, Int.mul_assoc 2 b c]
    omega
  have e3 : (2 * c + 1) * (a + b + 1) = 2 * (a * c) + 2 * (b * c) + 2 * c + a + b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
        Int.mul_assoc 2 c a, Int.mul_comm c a, Int.mul_assoc 2 c b, Int.mul_comm c b]
    omega
  have e4 : (2 * a + 1) * (2 * b + 1) = 4 * (a * b) + 2 * a + 2 * b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have h4 : 2 * a * (2 * b) = 4 * (a * b) := by
      rw [Int.mul_assoc 2 a (2 * b), ← Int.mul_assoc a 2 b, Int.mul_comm a 2,
          Int.mul_assoc 2 a b, ← Int.mul_assoc 2 2 (a * b)]
      rfl
    rw [h4]
    omega
  rw [e1, e2, e3, e4]
  omega
