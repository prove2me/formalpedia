-- Prove2me | solution 2 for NevoPeevaHallEngine.hallContrib_singleWeight_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:01:04.447496+00:00
-- url     : https://prove2.me/submissions/8ef41599-6709-44d3-ad5e-35da3d600d14

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n)
    (v0 : Fin n) (w : Nat) (Z : Fin n → Bool) (v : Fin n) :
    hallContrib G (singleWeight v0 w) Z v ≤ cond (v == v0) (w : Int) 0 := by
  unfold hallContrib singleWeight
  cases h : (v == v0) <;> cases neighbor G Z v <;> cases Z v <;> simp <;> omega
