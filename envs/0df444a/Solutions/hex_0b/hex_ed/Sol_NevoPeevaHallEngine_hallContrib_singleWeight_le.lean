-- Prove2me | solution 1 for NevoPeevaHallEngine.hallContrib_singleWeight_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:57:58.477084+00:00
-- url     : https://prove2.me/submissions/612d3034-f2d5-46e1-96cf-d0ea30764798

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
open NevoPeevaHallEngine
theorem solution {n : Nat} (G : SimpleGraph n)
    (v0 : Fin n) (w : Nat) (Z : Fin n → Bool) (v : Fin n) :
    hallContrib G (singleWeight v0 w) Z v ≤ cond (v == v0) (w : Int) 0 := by
  unfold hallContrib singleWeight
  by_cases h : v = v0
  · subst h; cases neighbor G Z v <;> cases Z v <;> simp
  · have : (v == v0) = false := beq_false_of_ne h
    rw [this]; cases neighbor G Z v <;> cases Z v <;> simp
