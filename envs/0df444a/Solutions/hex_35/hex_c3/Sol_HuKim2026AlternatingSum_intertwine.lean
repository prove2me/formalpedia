-- Prove2me | solution 1 for HuKim2026AlternatingSum.intertwine
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:00:27.256223+00:00
-- url     : https://prove2.me/submissions/fea3696f-7734-4229-bc10-307f3ec1c529

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_45.hex_7e.Thm_HuKim2026AlternatingSum_eps_eq_avgInv
import Mathlib

open Polynomial HuKim2026AlternatingSum

namespace HuKimIntertwineAux

theorem shift_eq_taylor (f : ℚ[X]) : shift f = taylor 1 f := by
  rw [taylor_apply, map_one]; rfl

theorem shift_add (f g : ℚ[X]) : shift (f + g) = shift f + shift g := by
  simp [shift]

theorem shift_C_mul (c : ℚ) (f : ℚ[X]) : shift (C c * f) = C c * shift f := by
  simp [shift]

theorem delta_add (f g : ℚ[X]) : delta (f + g) = delta f + delta g := by
  unfold delta; rw [shift_add]; ring

theorem delta_C_mul (c : ℚ) (f : ℚ[X]) : delta (C c * f) = C c * delta f := by
  unfold delta; rw [shift_C_mul]; ring

theorem delta_zero : delta 0 = 0 := by
  simp [delta, shift]

theorem delta_iter_zero (k : ℕ) : delta^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, delta_zero, ih]

theorem delta_iter_add (k : ℕ) (f g : ℚ[X]) :
    delta^[k] (f + g) = delta^[k] f + delta^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, delta_add, ih]

theorem delta_iter_C_mul (k : ℕ) (c : ℚ) (f : ℚ[X]) :
    delta^[k] (C c * f) = C c * delta^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, delta_C_mul, ih]

theorem natDegree_delta_lt (f : ℚ[X]) (hf : delta f ≠ 0) :
    (delta f).natDegree < f.natDegree := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf delta_zero
  have hs0 : shift f ≠ 0 := by
    intro h
    apply hf0
    have := degree_taylor f 1
    rw [← shift_eq_taylor, h, degree_zero] at this
    exact degree_eq_bot.mp this.symm
  have hdeg : (shift f).degree = f.degree := by
    rw [shift_eq_taylor]; exact degree_taylor f 1
  have hlc : (shift f).leadingCoeff = f.leadingCoeff := by
    rw [shift_eq_taylor]; exact leadingCoeff_taylor (r := (1 : ℚ)) (f := f)
  have h := degree_sub_lt_left hdeg hs0 hlc
  rw [hdeg] at h
  exact natDegree_lt_natDegree hf h

theorem delta_iter_eq_zero (k : ℕ) (f : ℚ[X]) (hk : f.natDegree < k) : delta^[k] f = 0 := by
  induction k generalizing f with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : delta f = 0
    · rw [h0, delta_iter_zero]
    · exact ih _ (by have := natDegree_delta_lt f h0; omega)

theorem avgInv_eq_sum (f : ℚ[X]) (N : ℕ) (hN : f.natDegree < N) :
    avgInv f = ∑ k ∈ Finset.range N, C ((-1 / 2 : ℚ) ^ k) * delta^[k] f := by
  unfold avgInv
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [delta_iter_eq_zero k f (by omega), mul_zero]

theorem avg_eq (h : ℚ[X]) : avg h = h + C (1 / 2 : ℚ) * delta h := by
  unfold avg delta
  have h2 : C (1 / 2 : ℚ) * (h + h) = h := by
    rw [← two_mul, ← mul_assoc]
    have : C (1 / 2 : ℚ) * 2 = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]
      norm_num
    rw [this, one_mul]
  calc C (1 / 2 : ℚ) * (h + shift h) = C (1 / 2 : ℚ) * (h + h) + C (1 / 2 : ℚ) * (shift h - h) := by
        ring
    _ = h + C (1 / 2 : ℚ) * (shift h - h) := by rw [h2]

theorem avgInv_avg (h : ℚ[X]) : avgInv (avg h) = h := by
  set N := max (avg h).natDegree h.natDegree + 1 with hN
  rw [avgInv_eq_sum (avg h) N (by omega)]
  have key : ∀ k : ℕ, C ((-1 / 2 : ℚ) ^ k) * delta^[k] (avg h)
      = C ((-1 / 2 : ℚ) ^ k) * delta^[k] h - C ((-1 / 2 : ℚ) ^ (k + 1)) * delta^[k + 1] h := by
    intro k
    rw [avg_eq, delta_iter_add, delta_iter_C_mul, Function.iterate_succ_apply' delta k h,
      ← Function.iterate_succ_apply' delta k h, Function.iterate_succ_apply delta k h, pow_succ,
      C_mul]
    have : C (-1 / 2 : ℚ) = - C (1 / 2 : ℚ) := by
      rw [← C_neg]; norm_num
    rw [this]
    ring
  rw [Finset.sum_congr rfl (fun k _ => key k),
    Finset.sum_range_sub' (fun k => C ((-1 / 2 : ℚ) ^ k) * delta^[k] h) N,
    delta_iter_eq_zero N h (by omega)]
  simp

theorem beta_add (a : ℚ) (p q : ℚ[X]) : beta a (p + q) = beta a p + beta a q := by
  unfold beta
  exact Polynomial.sum_add_index p q _ (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _)

theorem beta_monomial (a : ℚ) (n : ℕ) (c : ℚ) :
    beta a (monomial n c) = c * (Polynomial.bernoulli n).eval a := by
  unfold beta
  exact Polynomial.sum_monomial_index c _ (zero_mul _)

theorem beta_zero (a : ℚ) : beta a 0 = 0 := by
  unfold beta
  exact Polynomial.sum_zero_index _

theorem beta_sum (a : ℚ) (n : ℕ) (g : ℕ → ℚ[X]) :
    beta a (∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, beta a (g i) := by
  induction n with
  | zero => simp [beta_zero]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, beta_add, ih]

theorem beta_C_mul (a : ℚ) (c : ℚ) (p : ℚ[X]) : beta a (C c * p) = c * beta a p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, beta_add, hp, hq, beta_add, mul_add]
  | monomial n d => rw [C_mul_monomial, beta_monomial, beta_monomial, mul_assoc]

theorem delta_X_pow (n : ℕ) :
    delta ((X : ℚ[X]) ^ n) = ∑ j ∈ Finset.range n, monomial j (n.choose j : ℚ) := by
  unfold delta shift
  rw [pow_comp, X_comp, add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← C_mul_X_pow_eq_monomial, mul_comm, map_natCast]

theorem beta_delta_X_pow (a : ℚ) (n : ℕ) :
    beta a (delta ((X : ℚ[X]) ^ n)) = (n : ℚ) * a ^ (n - 1) := by
  rw [delta_X_pow, beta_sum]
  simp only [beta_monomial]
  cases n with
  | zero => simp
  | succ m =>
    have h := congrArg (Polynomial.eval a) (Polynomial.sum_bernoulli m)
    rw [Polynomial.eval_finsetSum] at h
    simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_monomial] at h
    rw [h]
    simp

theorem beta_delta (a : ℚ) (v : ℚ[X]) : beta a (delta v) = (derivative v).eval a := by
  induction v using Polynomial.induction_on' with
  | add p q hp hq => rw [delta_add, beta_add, hp, hq, derivative_add, eval_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, delta_C_mul, beta_C_mul, beta_delta_X_pow]
    simp [derivative_X_pow]

end HuKimIntertwineAux

open HuKimIntertwineAux

theorem solution (a : ℚ) (h v : ℚ[X]) :
    eps a (avg h) = h.eval a ∧ beta a (delta v) = (derivative v).eval a := by
  refine ⟨?_, beta_delta a v⟩
  rw [eps_eq_avgInv, avgInv_avg]
