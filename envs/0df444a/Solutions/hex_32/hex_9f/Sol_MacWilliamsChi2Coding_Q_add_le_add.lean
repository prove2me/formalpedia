-- Prove2me | solution 1 for MacWilliamsChi2Coding.Q.add_le_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:39:18.857699+00:00
-- url     : https://prove2.me/submissions/15ac66d8-3148-4406-8f07-caa16a1632df

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution {a b c d : Q} (h1 : Q.le a b) (h2 : Q.le c d) :
    Q.le (Q.add a c) (Q.add b d) := by
  unfold Q.le Q.add at *
  simp only []
  have ha : (0 : Int) < a.den := by have := a.den_pos; omega
  have hb : (0 : Int) < b.den := by have := b.den_pos; omega
  have hc : (0 : Int) < c.den := by have := c.den_pos; omega
  have hd : (0 : Int) < d.den := by have := d.den_pos; omega
  have m1 : a.num * b.den * ((c.den : Int) * d.den) ≤ b.num * a.den * ((c.den : Int) * d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (by omega))
  have m2 : c.num * d.den * ((a.den : Int) * b.den) ≤ d.num * c.den * ((a.den : Int) * b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (by omega) (by omega))
  have hcast1 : (((b.den * d.den : Nat) : Int)) = (b.den : Int) * d.den := Int.natCast_mul _ _
  have hcast2 : (((a.den * c.den : Nat) : Int)) = (a.den : Int) * c.den := Int.natCast_mul _ _
  rw [hcast1, hcast2, Int.add_mul, Int.add_mul]
  have e1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by
    rw [Int.mul_assoc a.num, ← Int.mul_assoc (c.den : Int) (b.den : Int),
        Int.mul_comm (c.den : Int) (b.den : Int), Int.mul_assoc (b.den : Int),
        ← Int.mul_assoc a.num]
  have e2 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by
    rw [Int.mul_assoc b.num, ← Int.mul_assoc (d.den : Int) (a.den : Int),
        Int.mul_comm (d.den : Int) (a.den : Int), Int.mul_assoc (a.den : Int),
        Int.mul_comm (d.den : Int) (c.den : Int), ← Int.mul_assoc b.num]
  have e3 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by
    rw [Int.mul_assoc c.num, Int.mul_comm (b.den : Int) (d.den : Int),
        ← Int.mul_assoc (a.den : Int) (d.den : Int), Int.mul_comm (a.den : Int) (d.den : Int),
        Int.mul_assoc (d.den : Int), ← Int.mul_assoc c.num]
  have e4 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by
    rw [Int.mul_assoc d.num, Int.mul_comm (a.den : Int) (c.den : Int),
        ← Int.mul_assoc (b.den : Int) (c.den : Int), Int.mul_comm (b.den : Int) (c.den : Int),
        Int.mul_assoc (c.den : Int), Int.mul_comm (b.den : Int) (a.den : Int),
        ← Int.mul_assoc d.num]
  rw [e1, e2, e3, e4]
  omega
