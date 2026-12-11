-- Prove2me | solution 1 for HuKim2026AlternatingSum.product_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:02:08.873469+00:00
-- url     : https://prove2.me/submissions/d844f2dd-1fd5-49b3-9f73-b9d4475efedd

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_35.hex_c3.Thm_HuKim2026AlternatingSum_intertwine
import Mathlib

open Polynomial HuKim2026AlternatingSum

namespace HuKimProductBernoulliAux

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

theorem beta_sum (a : ℚ) (s : Finset ℕ) (g : ℕ → ℚ[X]) :
    beta a (∑ i ∈ s, g i) = ∑ i ∈ s, beta a (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [beta_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, beta_add, ih]

theorem delta_prod (n : ℕ) :
    delta (X ^ n * (X - 1) ^ n : ℚ[X]) =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => Odd (n + i)),
        monomial (n + i) (2 * (n.choose i : ℚ)) := by
  have hshift : shift (X ^ n * (X - 1) ^ n : ℚ[X]) = X ^ n * (X + 1) ^ n := by
    unfold shift
    simp [mul_comm]
  unfold delta
  rw [hshift, ← mul_sub, sub_eq_add_neg (X : ℚ[X]) 1, add_pow, add_pow, ← Finset.sum_sub_distrib,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  split_ifs with hpar
  · have hodd : Odd (n - i) := by
      rcases hpar with ⟨k, hk⟩
      exact ⟨k - i, by omega⟩
    rw [hodd.neg_one_pow, one_pow, ← C_mul_X_pow_eq_monomial, pow_add, C_mul, map_natCast,
      map_ofNat]
    ring
  · have hev : Even (n - i) := by
      rcases Nat.not_odd_iff_even.mp hpar with ⟨k, hk⟩
      exact ⟨k - i, by omega⟩
    rw [hev.neg_one_pow, one_pow]
    ring

end HuKimProductBernoulliAux

open HuKimProductBernoulliAux

theorem solution (n : ℕ) (_hn : 1 ≤ n) (a : ℚ) :
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => Odd (n + i)),
        (n.choose i : ℚ) * (Polynomial.bernoulli (n + i)).eval a =
      1 / 2 * (derivative (X ^ n * (X - 1) ^ n : ℚ[X])).eval a := by
  have h1 := (intertwine a 0 (X ^ n * (X - 1) ^ n)).2
  rw [delta_prod, beta_sum] at h1
  simp only [beta_monomial] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
