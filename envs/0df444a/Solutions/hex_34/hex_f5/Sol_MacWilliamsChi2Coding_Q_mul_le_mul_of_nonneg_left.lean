-- Prove2me | solution 1 for MacWilliamsChi2Coding.Q.mul_le_mul_of_nonneg_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:39:35.541314+00:00
-- url     : https://prove2.me/submissions/1eef58b4-5295-4131-b551-9e2edcce4ea7

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution {c a b : Q} (hc : Q.le (Q.ofNat 0) c) (hab : Q.le a b) :
    Q.le (Q.mul c a) (Q.mul c b) := by
  simp only [Q.le, Q.mul, Q.ofNat] at *
  have hcnum : 0 ≤ c.num := by omega
  have hcden : (0 : Int) < c.den := by have := c.den_pos; omega
  have h1 : c.num * (c.den : Int) * (a.num * b.den) ≤ c.num * (c.den : Int) * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hcnum (by omega))
  have hc1 : (((c.den * b.den : Nat) : Int)) = (c.den : Int) * b.den := Int.natCast_mul _ _
  have hc2 : (((c.den * a.den : Nat) : Int)) = (c.den : Int) * a.den := Int.natCast_mul _ _
  rw [hc1, hc2]
  have e1 : c.num * a.num * (c.den * b.den) = c.num * c.den * (a.num * b.den) := by
    rw [Int.mul_assoc c.num, ← Int.mul_assoc a.num (c.den : Int), Int.mul_comm a.num (c.den : Int),
        Int.mul_assoc (c.den : Int), ← Int.mul_assoc c.num]
  have e2 : c.num * b.num * (c.den * a.den) = c.num * c.den * (b.num * a.den) := by
    rw [Int.mul_assoc c.num, ← Int.mul_assoc b.num (c.den : Int), Int.mul_comm b.num (c.den : Int),
        Int.mul_assoc (c.den : Int), ← Int.mul_assoc c.num]
  rw [e1, e2]
  exact h1
