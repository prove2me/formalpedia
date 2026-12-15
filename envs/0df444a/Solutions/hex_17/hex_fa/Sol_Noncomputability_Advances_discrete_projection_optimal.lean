-- Prove2me | solution 1 for Noncomputability.Advances.discrete_projection_optimal
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:13:30.631736+00:00
-- url     : https://prove2.me/submissions/3acbcbea-487a-4b60-b7a7-065f49c0cc8b

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Definitions.hex_28.hex_57.Def_NCChannels
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- Advances.Decay.Polynomial -/
section
/-!
# Polynomial approximation to the indicator of zero on a finite grid

Section VIII of the noncomputability manuscript. Summation by parts identifies
the reproducing kernel at the left endpoint. The two endpoint values of the
polynomial before differencing determine the squared error exactly.
-/

noncomputable section

namespace Noncomputability.Advances
open Polynomial Finset

namespace Grid

/-- Negative forward difference. -/
private def diff (p : ℝ[X]) : ℝ[X] := p - taylor 1 p

private def iter : ℕ → ℝ[X] → ℝ[X]
  | 0, p => p
  | k+1, p => diff (iter k p)

private lemma eval_shift (p : ℝ[X]) (i : ℕ) :
    (taylor 1 p).eval (i : ℝ) = p.eval ((i + 1 : ℕ) : ℝ) := by
  rw [taylor_apply, eval_comp, eval_add, eval_X, eval_C, Nat.cast_succ]

private lemma eval_diff (p : ℝ[X]) (i : ℕ) :
    (diff p).eval (i : ℝ) = p.eval (i : ℝ) - p.eval ((i+1 : ℕ) : ℝ) := by
  rw [diff, eval_sub, eval_shift]

private lemma iter_shift (p : ℝ[X]) (k : ℕ) :
    iter k (taylor 1 p) = taylor 1 (iter k p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, iter, diff, diff, ih, map_sub]

private lemma degree_diff (p : ℝ[X]) : (diff p).natDegree ≤ p.natDegree - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [diff, coeff_sub]
  rcases (show p.natDegree ≤ i by omega).eq_or_lt with h|h
  · rw [← h, coeff_taylor_natDegree, coeff_natDegree, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt h,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact h), sub_self]

private lemma degree_iter (p : ℝ[X]) (k : ℕ) : (iter k p).natDegree ≤ p.natDegree - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter]
    exact (degree_diff _).trans (by omega)

/-- Values on the grid immediately to the right of the left endpoint vanish. -/
private lemma iter_left (p : ℝ[X]) (k i : ℕ)
    (h : ∀ a < k, p.eval ((i+a+1 : ℕ) : ℝ) = 0) :
    (iter k p).eval (i : ℝ) = p.eval (i : ℝ) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [iter, eval_diff, ih i (fun a ha => h a (by omega)), ih (i+1) (by
      intro a ha
      rw [show i+1+a+1 = i+(a+1)+1 by omega]
      exact h (a+1) (by omega)), show p.eval ((i+1 : ℕ) : ℝ) = 0 from h 0 (by omega),
        sub_zero]

private lemma iter_right (p : ℝ[X]) (k i : ℕ)
    (h : ∀ a < k, p.eval ((i+a : ℕ) : ℝ) = 0) :
    (iter k p).eval (i : ℝ) = (-1 : ℝ)^k * p.eval ((i+k : ℕ) : ℝ) := by
  induction k generalizing i with
  | zero => rw [iter, pow_zero, one_mul, Nat.add_zero]
  | succ k ih =>
    have h0 := iter_left p k i (fun a ha => h (a+1) (by omega))
    rw [iter, eval_diff, h0, show p.eval (i : ℝ) = 0 from h 0 (by omega),
      ih (i+1) (by
        intro a ha
        rw [show i+1+a = i+(a+1) by omega]
        exact h (a+1) (by omega)), show i+1+k = i+(k+1) by omega, pow_succ]
    ring

private lemma by_parts (n : ℕ) (p q : ℝ[X]) (ht : p.eval ((n+1 : ℕ) : ℝ) = 0) :
    ∑ i ∈ range (n+1), (diff p).eval (i : ℝ) * q.eval (i : ℝ) =
      p.eval 0 * q.eval 0 -
        ∑ i ∈ range (n+1), (taylor 1 p).eval (i : ℝ) * (diff q).eval (i : ℝ) := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  let f (i : ℕ) := p.eval (i : ℝ) * q.eval (i : ℝ)
  calc
    _ = ∑ i ∈ range (n+1), (f i - f (i+1)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [eval_diff, eval_diff, eval_shift]
      dsimp only [f]
      ring
    _ = _ := by rw [sum_range_sub']; simp only [f, ht, zero_mul, sub_zero, Nat.cast_zero]

/-- Repeated summation by parts moves the differences onto the test polynomial. -/
private lemma reproduce (n s : ℕ) (p q : ℝ[X])
    (hl : ∀ a < s, p.eval ((a+1 : ℕ) : ℝ) = 0)
    (hr : ∀ a < s+1, p.eval ((n+1+a : ℕ) : ℝ) = 0)
    (hq : q.natDegree ≤ s) :
    ∑ i ∈ range (n+1), (iter (s+1) p).eval (i : ℝ) * q.eval (i : ℝ) =
      p.eval 0 * q.eval 0 := by
  induction s generalizing p q with
  | zero =>
    have h0 : diff q = 0 := by
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq), diff, taylor_C, sub_self]
    rw [iter, iter, by_parts n p q (hr 0 (by omega)), h0]
    simp
  | succ s ih =>
    have ht : (iter (s+1) p).eval ((n+1 : ℕ) : ℝ) = 0 := by
      rw [iter_left p (s+1) (n+1) (fun a ha => hr (a+1) (by omega))]
      exact hr 0 (by omega)
    have h0 : (iter (s+1) p).eval 0 = p.eval 0 := by
      simpa only [Nat.cast_zero] using
        iter_left p (s+1) 0 (by simpa only [zero_add] using hl)
    have hrec := ih (taylor 1 p) (diff q)
      (fun a ha => by rw [eval_shift]; exact hl (a+1) (by omega))
      (fun a ha => by rw [eval_shift]; exact hr (a+1) (by omega))
      ((degree_diff q).trans (by omega))
    have h1 : (taylor 1 p).eval 0 = 0 := by
      simpa only [Nat.cast_zero] using (eval_shift p 0).trans (hl 0 (by omega))
    rw [iter, by_parts _ _ _ ht, h0, ← iter_shift, hrec, h1, zero_mul, sub_zero]
/-- Roots at `1,...,s` and `n+1,...,n+s+1` remove all unwanted boundary terms. -/
private def seed (n s : ℕ) : ℝ[X] :=
  (∏ a ∈ range s, (C ((a : ℝ)+1) - X)) *
  ∏ a ∈ range (s+1), (C ((n : ℝ)+1+a) - X)

private lemma eval_seed (n s : ℕ) (x : ℝ) :
    (seed n s).eval x =
      (∏ a ∈ range s, ((a : ℝ)+1-x)) *
      ∏ a ∈ range (s+1), ((n : ℝ)+1+a-x) := by
  simp only [seed, eval_mul, eval_prod, eval_sub, eval_C, eval_X]

private lemma positive_seed (n s : ℕ) : 0 < (seed n s).eval 0 := by
  rw [eval_seed]
  simp only [sub_zero]
  exact mul_pos (prod_pos fun _ _ => by positivity) (prod_pos fun _ _ => by positivity)

private lemma left_seed (n s a : ℕ) (ha : a < s) :
    (seed n s).eval ((a+1 : ℕ) : ℝ) = 0 := by
  rw [eval_seed]
  apply mul_eq_zero.mpr
  left
  apply prod_eq_zero (mem_range.mpr ha)
  rw [Nat.cast_succ, sub_self]

private lemma right_seed (n s a : ℕ) (ha : a < s+1) :
    (seed n s).eval ((n+1+a : ℕ) : ℝ) = 0 := by
  rw [eval_seed]
  apply mul_eq_zero.mpr
  right
  apply prod_eq_zero (mem_range.mpr ha)
  rw [Nat.cast_add, Nat.cast_succ, sub_self]

private lemma degree_seed (n s : ℕ) : (seed n s).natDegree ≤ s + (s+1) := by
  have h (k : ℕ) (t : ℕ → ℝ) : (∏ a ∈ range k, (C (t a) - X)).natDegree ≤ k := by
    refine (natDegree_prod_le _ _).trans ?_
    have hone (a : ℕ) : (C (t a) - X).natDegree ≤ 1 := by
      simpa only [natDegree_C, natDegree_X, zero_le, max_eq_right] using
        (natDegree_sub_le (C (t a)) (X : ℝ[X]))
    simpa using sum_le_sum (s := range k) (fun a _ => hone a)
  unfold seed
  exact natDegree_mul_le.trans (add_le_add (h s _) (h (s+1) _))

private lemma right_value (n s : ℕ) :
    (-1 : ℝ)^s * (seed n s).eval ((s+1 : ℕ) : ℝ) =
      (∏ a ∈ range s, ((a : ℝ)+1)) *
        ∏ a ∈ range (s+1), ((n : ℝ)-a) := by
  rw [eval_seed, ← mul_assoc]
  congr 1
  · have h : (-1 : ℝ)^s = ∏ _ ∈ range s, (-1 : ℝ) := by rw [prod_const, card_range]
    rw [h, ← prod_mul_distrib, ← prod_range_reflect (fun a => (a : ℝ)+1) s]
    refine prod_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_succ, Nat.cast_one]
    ring
  · rw [← prod_range_reflect (fun a => (n : ℝ)-a) (s+1)]
    refine prod_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [Nat.add_sub_cancel, Nat.cast_sub (by omega), Nat.cast_succ]
    ring

private lemma endpoint (n s : ℕ) :
    (iter (s+1) (seed n s)).eval 0 =
      (seed n s).eval 0 -
      (∏ a ∈ range s, ((a : ℝ)+1)) *
        ∏ a ∈ range (s+1), ((n : ℝ)-a) := by
  have hl := iter_left (seed n s) s 0 (by simpa only [zero_add] using left_seed n s)
  have hr := iter_right (seed n s) s 1 (fun a ha => by
    rw [add_comm 1]; exact left_seed n s a ha)
  rw [show 1+s = s+1 by omega, right_value n s] at hr
  rw [iter, ← Nat.cast_zero (R := ℝ), eval_diff, hl, zero_add, hr]

private def kernel (n s : ℕ) : ℝ[X] :=
  C ((seed n s).eval 0)⁻¹ * iter (s+1) (seed n s)

private lemma kernel_degree (n s : ℕ) : (kernel n s).natDegree ≤ s := by
  have h := degree_seed n s
  exact (natDegree_C_mul_le _ _).trans ((degree_iter _ _).trans (by omega))

private lemma kernel_reproduce (n s : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ s) :
    ∑ i ∈ range (n+1), (kernel n s).eval (i : ℝ) * q.eval (i : ℝ) = q.eval 0 := by
  simp only [kernel, eval_mul, eval_C, mul_assoc, ← mul_sum]
  rw [reproduce n s _ _ (left_seed n s) (right_seed n s) hq,
    inv_mul_cancel_left₀ (positive_seed n s).ne']

private lemma kernel_zero (n s : ℕ) :
    1 - (kernel n s).eval 0 =
      ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a)) := by
  rw [kernel, eval_mul, eval_C, endpoint, prod_div_distrib, eval_seed]
  simp only [sub_zero]
  have h1 : 0 < ∏ a ∈ range s, ((a : ℝ)+1) := prod_pos fun _ _ => by positivity
  have h2 : 0 < ∏ a ∈ range (s+1), ((n : ℝ)+1+a) := prod_pos fun _ _ => by positivity
  field_simp
  ring

private lemma residual (n s : ℕ) :
    ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - (kernel n s).eval (i : ℝ))^2 =
      1 - (kernel n s).eval 0 := by
  let p := kernel n s
  let v (i : ℕ) := p.eval (i : ℝ)
  have b (i : ℕ) : ((if i = 0 then 1 else 0 : ℝ) - v i)^2 =
      (if i = 0 then 1 - 2 * v i else 0) + v i * v i := by
    split <;> ring
  change ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - v i)^2 = 1 - p.eval 0
  have h : ∑ i ∈ range (n+1), v i * v i = p.eval 0 :=
    kernel_reproduce n s p (kernel_degree n s)
  simp_rw [b]
  rw [sum_add_distrib, h, sum_ite_eq', if_pos (mem_range.mpr (Nat.succ_pos n))]
  dsimp only [v]
  rw [Nat.cast_zero]
  ring

private lemma optimal (n s : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ s) :
    ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - (kernel n s).eval (i : ℝ))^2 ≤
      ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - q.eval (i : ℝ))^2 := by
  let p := kernel n s
  let d := q - p
  have hd : d.natDegree ≤ s := by
    exact (natDegree_sub_le q p).trans (max_le hq (kernel_degree n s))
  have he : ∑ i ∈ range (n+1),
      ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ)) * d.eval (i : ℝ) = 0 := by
    simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
    rw [sum_ite_eq', if_pos (mem_range.mpr (Nat.succ_pos n)), kernel_reproduce n s d hd,
      Nat.cast_zero, sub_self]
  rw [← sub_zero (∑ i ∈ range (n+1),
    ((if i = 0 then 1 else 0 : ℝ) - q.eval (i : ℝ))^2)]
  have h0 := congrArg (fun x : ℝ => (-2)*x) he
  rw [mul_zero, mul_sum] at h0
  conv_rhs => arg 2; rw [← h0]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  dsimp only [d, p]
  rw [eval_sub]
  nlinarith [sq_nonneg (q.eval (i : ℝ) - (kernel n s).eval (i : ℝ))]

end Grid

/-- The error product is positive in the non-interpolating range. The kernel
attains it, and the error of every other polynomial of degree at most `s`
is at least as large. -/
theorem discrete_projection_optimal (n s : ℕ) (hs : s < n) :
    0 < ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a)) ∧
    ∃ p : ℝ[X], p.natDegree ≤ s ∧
      (∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 =
        ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a))) ∧
      ∀ q : ℝ[X], q.natDegree ≤ s →
        ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 ≤
        ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - q.eval (i : ℝ))^2 := by
  refine ⟨prod_pos ?_, Grid.kernel n s, Grid.kernel_degree n s,
    (Grid.residual n s).trans (Grid.kernel_zero n s), Grid.optimal n s⟩
  intro a ha
  have h : a < n := lt_of_lt_of_le (mem_range.mp ha) hs
  exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr h)) (by positivity)

/-- Exact squared error of the least-squares fit to the indicator of zero
on `0,...,n`. The polynomial has degree at most `s`. -/
theorem discrete_projection_polynomial (n s : ℕ) (hs : s < n) :
    ∃ p : ℝ[X], p.natDegree ≤ s ∧
      ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 =
      ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a)) := by
  obtain ⟨_, p, hp, h, _⟩ := discrete_projection_optimal n s hs
  exact ⟨p, hp, h⟩

end Noncomputability.Advances
end
end

open Polynomial Finset

theorem solution : ∀ (n s : ℕ) (hs : s < n),
    0 < ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a)) ∧
    ∃ p : ℝ[X], p.natDegree ≤ s ∧
      (∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 =
        ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a))) ∧
      ∀ q : ℝ[X], q.natDegree ≤ s →
        ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 ≤
        ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - q.eval (i : ℝ))^2 :=
  @Noncomputability.Advances.discrete_projection_optimal
