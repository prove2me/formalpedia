-- Prove2me | solution 1 for MacWilliamsChi2Coding.Q.le_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:39:01.878437+00:00
-- url     : https://prove2.me/submissions/51f1cba4-ec0b-4876-880c-7cb0004968ee

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution {a b c : Q} (h1 : Q.le a b) (h2 : Q.le b c) : Q.le a c := by
  unfold Q.le at *
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have m1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := a.den_pos; omega)
  have r1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have r2 : a.num * b.den * c.den = a.num * c.den * b.den := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have r3 : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hfinal : a.num * c.den * b.den ≤ c.num * a.den * b.den := by omega
  exact Int.le_of_mul_le_mul_right hfinal hb
