-- Prove2me | solution 1 for MacWilliamsChi2Coding.Q.pow_antitone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:40:25.885094+00:00
-- url     : https://prove2.me/submissions/71927645-d8c2-4e67-8704-80c4bbc656ca

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_b3.hex_13.Thm_MacWilliamsChi2Coding_Q_le_refl
import Theorems.hex_21.hex_c6.Thm_MacWilliamsChi2Coding_Q_le_trans
import Theorems.hex_68.hex_a8.Thm_MacWilliamsChi2Coding_Q_pow_nonneg

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution {x : Q} (h0 : Q.le (Q.ofNat 0) x) (h1 : Q.le x (Q.ofNat 1)) :
    ∀ {a b : Nat}, a ≤ b → Q.le (Q.pow x b) (Q.pow x a) := by
  intro a b hab
  have hstep : ∀ k, Q.le (Q.pow x (k + 1)) (Q.pow x k) := by
    intro k
    have hpk := Q.pow_nonneg h0 k
    simp only [Q.pow, Q.le, Q.mul, Q.ofNat] at h0 h1 hpk ⊢
    have hpk_nn : 0 ≤ (Q.pow x k).num := by omega
    have hx_le : x.num ≤ (x.den : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hx_le hpk_nn
    have hmul_den : ((Q.pow x k).num * x.num) * ((Q.pow x k).den : Int) ≤
        ((Q.pow x k).num * (x.den : Int)) * ((Q.pow x k).den : Int) :=
      Int.mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg _)
    have hcast : (((x.den * (Q.pow x k).den : Nat) : Int)) = (x.den : Int) * ((Q.pow x k).den : Int) :=
      Int.natCast_mul _ _
    rw [hcast, Int.mul_comm x.num (Q.pow x k).num, ← Int.mul_assoc (Q.pow x k).num (x.den : Int)]
    exact hmul_den
  induction hab with
  | refl => exact Q.le_refl _
  | @step m _ ih => exact Q.le_trans (hstep m) ih
