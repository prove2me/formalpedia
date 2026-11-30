-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_3_2_affine_phase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:03:25.531139+00:00
-- url     : https://prove2.me/submissions/90febff5-a76d-43fe-aad9-018841cecc05

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Complex

theorem solution :
    (∀ w : ℕ, I ^ (w % 2) = I ^ w * (-1) ^ (w.choose 2)) ∧
    (∀ a b : Bool, I ^ (xor a b).toNat = I ^ a.toNat * I ^ b.toNat * (-1) ^ (a.toNat * b.toNat)) := by
  refine ⟨?_, ?_⟩
  · intro w
    induction w with
    | zero => simp
    | succ n ih =>
      have hc : (n + 1).choose 2 = n.choose 2 + n := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]; ring
      rw [hc, pow_add, pow_one, pow_add]
      have hII : I * I = -1 := I_mul_I
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (k + k + 1) % 2 = 1 := by omega
        have h0 : (k + k) % 2 = 0 := by omega
        rw [h1]; rw [h0] at ih
        have hk : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
        rw [hk]; simp only [pow_zero, pow_one] at ih ⊢
        linear_combination I * ih
      · have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
        have h0 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1]; rw [h0] at ih
        have hk : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hk]; simp only [pow_zero, pow_one] at ih ⊢
        linear_combination (-I) * ih + hII
  · intro a b
    cases a <;> cases b <;> simp
