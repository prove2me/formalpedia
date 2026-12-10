-- Prove2me | solution 1 for HuKim2026AlternatingSum.euler_zero_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:12:28.110227+00:00
-- url     : https://prove2.me/submissions/14a9ecaf-25a1-413a-9639-c0d18f06a114

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib
open HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem solution (r : ℕ) :
    2 * (euler r).eval 0 = 2 * (0 : ℚ) ^ r - ∑ j ∈ range r, (r.choose j : ℚ) * (euler j).eval 0 := by
  have hE : ∀ (k : ℕ) (x : ℚ) (g : ℚ[X]), eval x (delta^[k+1] g) =
      eval (x+1) (delta^[k] g) - eval x (delta^[k] g) := by
    intro k x g
    rw [Function.iterate_succ_apply']
    simp [delta, shift, eval_comp]
  have hev : ∀ (k : ℕ) (g : ℚ[X]), (delta^[k] g).eval = (fwdDiff (1:ℚ))^[k] g.eval := by
    intro k g
    induction k with
    | zero => rfl
    | succ k ih =>
      funext x
      rw [hE, Function.iterate_succ_apply', ← ih]
      simp [fwdDiff]
  have hZ : ∀ (g : ℚ[X]) (k : ℕ), g.natDegree < k → delta^[k] g = 0 := by
    intro g k hk
    apply Polynomial.funext; intro x
    have := congrFun (hev k g) x
    rw [eval_zero, this, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk]; rfl
  have hex : ∀ (f : ℚ[X]) (x : ℚ), (avgInv f).eval x + (avgInv f).eval (x + 1) = 2 * f.eval x := by
    intro f x
    simp only [avgInv, eval_finset_sum, eval_mul, eval_C, ← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ range (f.natDegree + 1), ((-1/2:ℚ)^k * eval x (delta^[k] f) + (-1/2:ℚ)^k * eval (x+1) (delta^[k] f)) =
        2 * ((-1/2:ℚ)^k * eval x (delta^[k] f) - (-1/2:ℚ)^(k+1) * eval x (delta^[k+1] f)) := by
      intro k _
      rw [hE]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub']
    rw [hZ f (f.natDegree + 1) (by omega)]; simp
  have huniq : ∀ (f g : ℚ[X]), (∀ x : ℚ, g.eval x + g.eval (x + 1) = 2 * f.eval x) → avgInv f = g := by
    intro f g hg
    set d := g - avgInv f with hd
    have hd1 : ∀ x : ℚ, d.eval x + d.eval (x + 1) = 0 := by
      intro x; simp only [hd, eval_sub]; linarith [hg x, hex f x]
    have hd2 : ∀ n : ℕ, d.eval (2 * (n : ℚ)) = d.eval 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have a1 := hd1 (2 * (n : ℚ)); have a2 := hd1 (2 * (n : ℚ) + 1)
        push_cast
        rw [show 2 * ((n : ℚ) + 1) = 2 * (n : ℚ) + 1 + 1 by ring]
        linarith
    have hp : d - C (d.eval 0) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * (n : ℚ))
      · intro a b hab; simpa using hab
      · intro n; simp [hd2 n]
    have hc : d = C (d.eval 0) := sub_eq_zero.mp hp
    have h0 := hd1 0
    rw [hc] at h0; simp at h0
    have : d = 0 := by rw [hc, h0, C_0]
    rw [hd] at this; exact (sub_eq_zero.mp this).symm
  have h1 := huniq ((X + 1) ^ r) (∑ j ∈ range (r + 1), C (r.choose j : ℚ) * avgInv (X ^ j)) (by
    intro x
    simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, ← Finset.sum_add_distrib]
    rw [add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have := hex (X ^ j) x; simp only [eval_pow, eval_X] at this
    rw [one_pow, mul_one]; linear_combination (r.choose j : ℚ) * this)
  have h2 := huniq ((X + 1) ^ r) ((avgInv (X ^ r)).comp (X + 1)) (by
    intro x; simp only [eval_comp, eval_add, eval_X, eval_one, eval_pow]
    have := hex (X ^ r) (x + 1); simp only [eval_pow, eval_X] at this
    exact this)
  have h3 := congrArg (eval 0) (h2.symm.trans h1)
  simp only [eval_comp, eval_add, eval_X, eval_one, zero_add, eval_finset_sum, eval_mul, eval_C] at h3
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h3
  have h4 := hex (X ^ r) 0
  simp only [eval_pow, eval_X, zero_add] at h4
  simp only [euler]; linarith


