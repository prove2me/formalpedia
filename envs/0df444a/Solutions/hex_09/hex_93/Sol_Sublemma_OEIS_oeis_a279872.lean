-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a279872
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:19.087887+00:00
-- url     : https://prove2.me/submissions/30a1b92b-77c4-42d0-b2b3-65f5271c3ab6

import Mathlib
import Definitions.hex_86.hex_7a.Def_Sublemma_Rem_oeis_a279872

set_option autoImplicit false

open Problem
open PowerSeries

open Problem PowerSeries

lemma S (t : ℕ) (x y : ℤ) : state (t+1) (x,y) = rule (state t (x,y)) ((state t (x+1,y)).toNat +
    (state t (x-1,y)).toNat + (state t (x,y+1)).toNat + (state t (x,y-1)).toNat) := by
  show rule _ _ = _
  congr 1
  simp only [nbrs, List.countP_cons, List.countP_nil]
  cases state t (x+1,y) <;> cases state t (x-1,y) <;> cases state t (x,y+1) <;> cases state t (x,y-1) <;> rfl

lemma L (t : ℕ) : ∀ x y : ℤ, t < x+y ∨ t < x-y ∨ t < -x+y ∨ t < -x-y → state t (x,y) = decide (t%2=1) := by
  induction t with
  | zero => intro x y h; show decide _ = _; simp; omega
  | succ t ih =>
    intro x y h
    rw [S, ih x y (by omega), ih (x+1) y (by omega), ih (x-1) y (by omega), ih x (y+1) (by omega),
      ih x (y-1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, Nat.add_mod] <;> rfl

lemma Y (t : ℕ) : ∀ x y, state t (x,-y) = state t (x,y) := by
  induction t with
  | zero => intro x y; show decide _ = decide _; simp
  | succ t ih =>
    intro x y
    rw [S, S, ih, ih (x+1), ih (x-1), show -y+1 = -(y-1) by ring, show -y-1 = -(y+1) by ring, ih x (y-1),
      ih x (y+1)]
    congr 1; omega

lemma H (t : ℕ) : ∀ x : ℤ, state t (x,0) = if -t ≤ x ∧ x ≤ t then decide (t%2=0) else decide (t%2=1) := by
  induction t with
  | zero => intro x; show decide _ = _; by_cases x = 0 <;> (simp [*]; try omega)
  | succ t ih =>
    intro x
    have := L t x 1
    rw [S]; simp only [zero_add, zero_sub]
    rw [Y t x 1, ih x, ih (x+1), ih (x-1)]
    split_ifs <;> rcases Nat.mod_two_eq_zero_or_one t with h | h <;> cases hb : state t (x,1) <;>
      simp [h, hb, Nat.add_mod] at this ⊢ <;> first | rfl | omega

lemma V (n : ℕ) : (a n : ℚ) = if n%2=0 then 2^(n+1)-1 else 0 := by
  have hs := geom_sum_mul (2:ℚ) (n+1)
  have hr := Finset.sum_range_reflect (fun k => (2:ℚ)^k) (n+1)
  unfold a
  rw [Finset.sum_congr rfl fun k hk => by rw [H, if_pos (show -(n:ℤ) ≤ k-n ∧ (k:ℤ)-n ≤ n by simp at hk; omega)]]
  by_cases h : n%2=0 <;> simp [h] at hr hs ⊢
  linarith

theorem solution :
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) ∧
    A = (2 * X ^ 2 + 1) * (4 * X ^ 4 - 5 * X ^ 2 + 1)⁻¹ := by
  have R (n) (hn : 3 < n) : (a n : ℚ) = 5 * a (n-2) - 4 * a (n-4) := by
    rw [V, V, V]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, show (n-2)%2=0 by omega, show (n-4)%2=0 by omega]
      rw [show n+1 = n-4+1+4 by omega, show n-2+1 = n-4+1+2 by omega]; ring
    · simp [h, show (n-2)%2=1 by omega, show (n-4)%2=1 by omega]
  refine ⟨fun n hn => by exact_mod_cast R n hn, ?_⟩
  rw [eq_mul_inv_iff_mul_eq (by simp), show A*(4*X^4-5*X^2+1) = C 4*(X^4*A) - C 5*(X^2*A) + A by
    simp only [map_ofNat]; ring, show (2:ℚ⟦X⟧)*X^2+1 = C 2*X^2+1 by simp only [map_ofNat]]
  ext n
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [coeff_X_pow_mul', coeff_X_pow, coeff_one, A, V] <;> norm_num
  · simp [coeff_X_pow_mul', coeff_X_pow, coeff_one, A, h, show 2 ≤ n by omega, show n ≠ 0 by omega,
      show n ≠ 2 by omega]
    linarith [R n h]
