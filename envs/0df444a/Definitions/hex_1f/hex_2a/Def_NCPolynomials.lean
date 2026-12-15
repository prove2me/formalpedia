-- Prove2me | Definitions.hex_1f.hex_2a.Def_NCPolynomials
-- name    : NCPolynomials
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:07:10.383581+00:00
-- url     : https://prove2.me/theorems/1f2aadc8-8d51-5619-944a-5ed425de19d8
-- title:
--   Polynomial filters for tensor powers of projections
-- statement:
--   The spectrum of a sum of commuting copies of a projection records the number of successful tests. Polynomials in this sum control the contribution from the all-successful subspace. Estimates of the resulting Schmidt ranks and entropies are uniform over input vectors.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Advances.Decay.Polynomial, Advances.Decay.PolynomialBound, Advances.Decay.PolynomialIntegral, Advances.Decay.PolynomialEntropy.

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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card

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

/- Advances.Decay.PolynomialBound -/
section
/-!
# Finite exponential estimate for the grid approximation

The product formula gives an explicit bound at every positive blocklength
without having to estimate a Riemann sum.
-/

noncomputable section

namespace Noncomputability.Advances
open Polynomial Finset

private lemma grid_factor (n a : ℕ) (ha : a < n) :
    ((n : ℝ)-a)/(n+1+a) ≤ Real.exp (-(2*(a:ℝ)+1)/(2*n)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h : (n : ℝ)+1+a ≤ 2*n := by
    have hn' : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
    linarith
  apply le_trans _ (Real.add_one_le_exp _)
  rw [neg_div]
  have h1 := div_le_div_of_nonneg_left (show 0 ≤ 2*(a:ℝ)+1 by positivity)
      (show 0 < (n:ℝ)+1+a by positivity) h
  calc
    _ = -((2*(a:ℝ)+1)/(n+1+a)) + 1 := by field_simp; ring
    _ ≤ _ := add_le_add_left (neg_le_neg h1) 1

private lemma grid_exponent (n s : ℕ) :
     ∑ a ∈ range s, (-(2*(a:ℝ)+1)/(2*n)) = -(s : ℝ)^2 / (2*n) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, ← add_div]
    ring

theorem grid_product_bound (n s : ℕ) (hs : s < n) :
    ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a)) ≤
      Real.exp (-((s : ℝ)+1)^2/(2*n)) := by
  have h (a : ℕ) (ha : a ∈ range (s+1)) : a < n := lt_of_lt_of_le (mem_range.mp ha) hs
  have he := grid_exponent n (s+1)
  rw [Nat.cast_succ] at he
  rw [← he, Real.exp_sum]
  exact prod_le_prod (fun a ha => div_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr (h a ha).le)) (by positivity))
    (fun a ha => grid_factor n a (h a ha))

lemma grid_floor_lt (n : ℕ) (v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hv' : v < 1) :
    ⌊v * (n:ℝ)⌋₊ < n :=
  (Nat.floor_lt (by positivity)).mpr (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hn) hv')

/-- A degree cap proportional to the length yields an exponentially small
squared approximation error at each grid point. -/
theorem discrete_projection_exponential (n : ℕ) (v : ℝ) (hn : 0 < n)
    (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌊v * (n:ℝ)⌋₊ ∧ ∀ i : ℕ, i ≤ n →
      ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 ≤ Real.exp (-(n:ℝ)*v^2/2) := by
  have h := grid_floor_lt n v hn hv hv'
  obtain ⟨p, hp, eq⟩ := discrete_projection_polynomial _ _ h
  refine ⟨p, hp, fun i hi => ?_⟩
  have h₁ := eq.le.trans (grid_product_bound _ _ h)
  refine (single_le_sum (f := fun k : ℕ =>
    ((if k = 0 then 1 else 0 : ℝ) - p.eval (k : ℝ))^2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hi))).trans (h₁.trans ?_)
  refine Real.exp_le_exp.mpr ?_
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₂ := pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one (v*n)).le 2
  calc
    _ ≤ -(v*(n:ℝ))^2/(2*n) := div_le_div_of_nonneg_right (neg_le_neg h₂) (by positivity)
    _ = _ := by field_simp

end Noncomputability.Advances
end
end

/- Advances.Decay.PolynomialIntegral -/
section
/-!
# Sharp exponential rate of the discrete projection filter

A right endpoint sum bounds the integral on every complete subinterval.
The last, possibly incomplete, subinterval costs at most one endpoint
value. This gives the required exponent with an explicit finite prefactor.
-/

noncomputable section
namespace Noncomputability.Advances
open Finset Polynomial MeasureTheory

private def slope (x : ℝ) := Real.log ((1+x)/(1-x))

private lemma slope_mono {v : ℝ} (hv : v < 1) : MonotoneOn slope (Set.Icc 0 v) := by
  intro x hx y hy h
  have hx₀ := hx.1
  have hx₁ := sub_pos.mpr (hx.2.trans_lt hv)
  have hy₁ := sub_pos.mpr (hy.2.trans_lt hv)
  refine Real.log_le_log (div_pos (by positivity) hx₁) ?_
  rw [div_le_div_iff₀ hx₁ hy₁]
  linarith

private lemma slope_integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable slope volume a b := by
  apply MonotoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact (slope_mono hb).mono (Set.Icc_subset_Icc ha le_rfl)

private lemma slope_ge {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    2*x ≤ slope x := by
  have h := Real.sum_range_le_log_div hx hx' 1
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at h
  unfold slope
  linarith

theorem decay_integral_lower (v : ℝ) (hv : 0 ≤ v) (hv' : v < 1) :
    v ^ 2 ≤ ∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)) := by
  have hint : IntervalIntegrable (fun x : ℝ => 2*x) volume 0 v :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hv hint (slope_integrable le_rfl hv hv')
    (fun _ hx => slope_ge hx.1 (hx.2.trans_lt hv'))
  rw [intervalIntegral.integral_const_mul, integral_id] at h
  refine le_trans (le_of_eq ?_) h
  ring

private lemma slope_rect (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hw : n * (b-a) ≤ 1) :
    n * (∫ x in a..b, slope x) ≤ slope b := by
  have h := intervalIntegral.integral_mono_on hab (slope_integrable ha hab hb)
    (intervalIntegrable_const (c := slope b)) (fun x hx =>
      slope_mono hb ⟨ha.trans hx.1, hx.2⟩ ⟨ha.trans hab, le_rfl⟩ hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have h₀ : 0 ≤ slope b := (mul_nonneg (by positivity : (0 : ℝ) ≤ 2) (ha.trans hab)).trans
    (slope_ge (ha.trans hab) hb)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left h₀ hw

private lemma slope_sum (n s : ℕ) (hs : s < n) :
    n * (∫ x in (0:ℝ)..((s:ℝ)/n), slope x) ≤
      ∑ a ∈ range (s+1), slope ((a:ℝ)/n) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  induction s with
  | zero => simp [slope]
  | succ s ih =>
    have hx : (s:ℝ)/n ≤ ((s.succ:ℕ):ℝ)/n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hn.le
    have ht : ((s.succ:ℕ):ℝ)/n < 1 := (div_lt_one hn).mpr (Nat.cast_lt.mpr hs)
    have hw : (n:ℝ) * (((s.succ:ℕ):ℝ)/n - (s:ℝ)/n) ≤ 1 := by
      rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left, mul_div_cancel₀ _ hn.ne']
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (slope_integrable le_rfl (by positivity) (hx.trans_lt ht))
      (slope_integrable (by positivity) hx ht), mul_add, sum_range_succ]
    exact add_le_add (ih (by omega)) (slope_rect n (by positivity) hx ht hw)

private lemma slope_floor_sum (n : ℕ) (v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hv' : v < 1) :
    n * (∫ x in (0:ℝ)..v, slope x) ≤
      (∑ a ∈ range (⌊v * (n:ℝ)⌋₊+1), slope ((a:ℝ)/n)) + slope v := by
  let s := ⌊v * (n:ℝ)⌋₊
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs : s < n := grid_floor_lt n v hn hv hv'
  have hx : (s:ℝ)/n ≤ v := (div_le_iff₀ hn').mpr (Nat.floor_le (by positivity))
  have hw : (n:ℝ)*(v-(s:ℝ)/n) ≤ 1 := by
    rw [mul_sub, mul_div_cancel₀ _ hn'.ne']
    dsimp only [s]
    linarith only [Nat.lt_floor_add_one (v*n)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (slope_integrable le_rfl (by positivity) (hx.trans_lt hv'))
    (slope_integrable (by positivity) hx hv'), mul_add]
  exact add_le_add (slope_sum n s hs) (slope_rect n (by positivity) hx hv' hw)

private lemma slope_factor (n a : ℕ) (ha : a < n) :
    ((n:ℝ)-a)/(n+1+a) ≤ Real.exp (-(slope ((a:ℝ)/n))) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h : 0 < (n:ℝ)-a := sub_pos.mpr (Nat.cast_lt.mpr ha)
  have he : (1 + (a:ℝ)/n)/(1 - (a:ℝ)/n) = ((n:ℝ)+a)/(n-a) := by
    field_simp
  rw [slope, he, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  exact div_le_div_of_nonneg_left h.le (by positivity) (by linarith)

/-- The squared residual has the manuscript's exponential rate with a
finite prefactor independent of the blocklength. -/
theorem discrete_projection_integral (n : ℕ) (v : ℝ) (hn : 0 < n) (hv : 0 ≤ v)
    (hv' : v < 1) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌊v * (n:ℝ)⌋₊ ∧
      ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 ≤
      Real.exp (Real.log ((1+v)/(1-v)) -
        n * (∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) := by
  have hs := grid_floor_lt n v hn hv hv'
  obtain ⟨p, hp, eq⟩ := discrete_projection_polynomial _ _ hs
  refine ⟨p, hp, eq.le.trans ?_⟩
  have h (a : ℕ) (ha : a ∈ range (⌊v*(n:ℝ)⌋₊+1)) : a < n :=
    lt_of_lt_of_le (mem_range.mp ha) hs
  refine (prod_le_prod (fun a ha => div_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr (h a ha).le)) (by positivity))
    (fun a ha => slope_factor n a (h a ha))).trans ?_
  rw [← Real.exp_sum, sum_neg_distrib, Real.exp_le_exp]
  have hsum := slope_floor_sum n v hn hv hv'
  unfold slope at hsum ⊢
  linarith only [hsum]

end Noncomputability.Advances
end
end

/- Advances.Decay.PolynomialEntropy -/
section
/-!
# Entropy from truncated probability masses

No ordering on the spectrum is needed. A small upper bound on every
`K`-entry mass forces high entropy. One large `K`-entry mass gives a
complementary upper bound.
-/

noncomputable section

namespace Noncomputability.Advances
open Finset

/-- If every set of at most `K` indices has mass at most `w`, the mass
in entries of size at most `w/K` is at least `1-w`. -/
theorem truncation_entropy_lower {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (K : ℕ) (hK : 0 < K)
    (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1)
    (hcap : ∀ s : Finset ι, s.card ≤ K → ∑ i ∈ s, p i ≤ w) :
    (1 - w) * (Real.log K - Real.log w) ≤ ∑ i, -(p i) * Real.log (p i) := by
  classical
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hl : 0 ≤ Real.log K - Real.log w := sub_nonneg.mpr
    (Real.log_le_log hw (hw'.trans (by exact_mod_cast hK)))
  let s := univ.filter fun i => w/K < p i
  have hs : s.card < K := by
    by_contra! bad
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq bad
    have hne : t.Nonempty := card_pos.mp (ht.symm ▸ hK)
    have hmass : ∑ _ ∈ t, w / (K:ℝ) < ∑ i ∈ t, p i :=
      sum_lt_sum_of_nonempty hne (fun i hi => (mem_filter.mp (hts hi)).2)
    rw [sum_const, nsmul_eq_mul, ht, mul_div_cancel₀ _ hK'.ne'] at hmass
    exact hmass.not_ge (hcap t ht.le)
  have hu : (1 - w) ≤ ∑ i ∈ sᶜ, p i := by
    have hparts := sum_compl_add_sum s p
    rw [hsum] at hparts
    linarith only [hparts, hcap s hs.le]
  have hn (i : ι) : 0 ≤ -(p i) * Real.log (p i) := by
    have hi : p i ≤ 1 := (single_le_sum (fun j _ => hp j) (mem_univ i)).trans_eq hsum
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp i)) (Real.log_nonpos (hp i) hi)
  refine (mul_le_mul_of_nonneg_right hu hl).trans ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (sum_le_univ_sum_of_nonneg hn)
  intro i hi
  have hlow : p i ≤ w / K := by
    exact not_lt.mp fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, h⟩)
  rcases (hp i).eq_or_lt with h|h
  · rw [← h, neg_zero, zero_mul, zero_mul]
  have hlog := Real.log_le_log h hlow
  rw [Real.log_div hw.ne' hK'.ne'] at hlog
  rw [neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog]) (hp i)

private lemma entropy_tangent {x : ℝ} (hx : 0 ≤ x) {a : ℝ} (ha : 0 < a) :
    -x * Real.log x ≤ x * Real.log a + a⁻¹ - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (inv_pos.mpr ha).le
  have h := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr ha) hx)
  rw [Real.log_div (inv_pos.mpr ha).ne' hx.ne', Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at h'
  linarith only [h']

private lemma entropy_subset {ι : Type*} (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s : Finset ι) (K : ℕ) (hK : 0 < K) (hs : s.card ≤ K) :
    ∑ i ∈ s, -(p i) * Real.log (p i) ≤
      (∑ i ∈ s, p i) * (Real.log 2 + Real.log K) + 1/2 - ∑ i ∈ s, p i := by
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have ha : 0 < 2*(K:ℝ) := by positivity
  refine (sum_le_sum (s := s) fun i _ => entropy_tangent (hp i) ha).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul,
    Real.log_mul (by positivity) hK'.ne']
  have h : (s.card:ℝ) * (2*(K:ℝ))⁻¹ ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (inv_pos.mpr ha).le).trans ?_
    field_simp
    exact le_rfl
  exact sub_le_sub (add_le_add_right h _) le_rfl

/-- A set of size at most `K` capturing most of the mass constrains entropy.
The additive constant is one bit. All logs here are natural. -/
theorem truncation_entropy_upper {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (K : ℕ) (hK : 0 < K)
    (s : Finset ι) (hs : s.card ≤ K) :
    ∑ i, -(p i) * Real.log (p i) ≤
      Real.log K + Real.log 2 + (1 - ∑ i ∈ s, p i) * Real.log (Fintype.card ι) := by
  classical
  have hcard : 0 < Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at hsum
  have hlt := entropy_subset p hp s K hK hs
  have hrt := entropy_subset p hp sᶜ _ hcard (card_le_univ _)
  have hparts : ∑ i ∈ sᶜ, p i = 1 - ∑ i ∈ s, p i :=
    eq_sub_of_add_eq ((sum_compl_add_sum s p).trans hsum)
  have hu : ∑ i ∈ s, p i ≤ 1 := (sum_le_univ_sum_of_nonneg hp).trans_eq hsum
  have hz : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  rw [hparts] at hrt
  rw [← sum_add_sum_compl s]
  linarith only [hlt, hrt, mul_le_of_le_one_left hz hu]

end Noncomputability.Advances
end
end

/- Advances.Decay.PolynomialDecay -/
section
/-! # From a uniform overlap bound to a lower bound on regularized entropy

The index n represents n+1 uses. We retain the loss of one bit due to
rounding the rank budget down until the final limit.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open Filter Topology

lemma rankBudget_log_bounds (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    (((n+1 : ℕ) : ℝ) * R - 1) * Real.log 2 ≤ Real.log (rankBudget R n) ∧
    Real.log (rankBudget R n) ≤ ((n+1 : ℕ) : ℝ) * R * Real.log 2 := by
  rw [rankBudget, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le) Scalar.log_two_pos.le
  · exact mul_le_mul_of_nonneg_right
      (Nat.floor_le (mul_nonneg (by positivity) hR)) Scalar.log_two_pos.le

theorem entropy_of_decay_block (T : Channel) (R b : ℝ) (hR : 0 ≤ R)
    (hb : 0 < b) (hb' : b < 1) (n : ℕ) (hw : overlap T R n ≤ b ^ (n+1)) :
    (1 - b ^ (n+1)) * (R - Scalar.log2 b - 1 / ((n+1 : ℕ) : ℝ)) ≤ T.h n := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  have hn : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hw' : b ^ (n+1) ≤ 1 := pow_le_one₀ hb.le hb'.le
  have hlog := Scalar.log_two_pos
  rw [Channel.h, le_div_iff₀ hn, le_div_iff₀ hlog, Channel.le_minimumEntropy_iff_pure]
  intro v hv
  let ρ := (positiveTensorPower T.kraus n).output (pureState v hv)
  have hl := truncation_entropy_lower ρ.weights ρ.weights_nonneg ρ.weights_sum
    (rankBudget R n) (rankBudget_pos R n) (b ^ (n+1)) (by positivity) hw'
    (fun s hs => (mass_le_maxMass _ _ v hv s hs).trans hw)
  suffices (1 - b ^ (n+1)) * (R - Scalar.log2 b - 1 / ((n+1 : ℕ) : ℝ)) *
        ((n+1 : ℕ) : ℝ) * Real.log 2 ≤
        (1 - b ^ (n+1)) * (Real.log (rankBudget R n) - Real.log (b ^ (n+1))) by
    apply this.trans
    simpa only [DensityMatrix.vonNeumann, shannon, neg_mul, sum_neg_distrib] using hl
  rw [Real.log_pow b]
  calc
    _ = (1 - b ^ (n+1)) * ((((n+1 : ℕ) : ℝ) * R - 1) * Real.log 2 -
          ((n+1 : ℕ) : ℝ) * Real.log b) := by
        unfold Scalar.log2
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (rankBudget_log_bounds R hR n).1 le_rfl) (sub_nonneg.mpr hw')

lemma one_div_block_tendsto :
    Tendsto (fun n : ℕ => (1:ℝ) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The entropy implication in Section VIII, with the optimal logarithmic gain. -/
theorem entropy_of_decay (T : Channel) (R b : ℝ) (hR : 0 ≤ R) (hb : 0 < b)
    (hb' : b < 1) (hw : ∀ n, overlap T R n ≤ b ^ (n+1)) :
    R - Scalar.log2 b ≤ T.hInf := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').comp (tendsto_add_atTop_nat 1)
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul
    ((tendsto_const_nhds (x := R - Scalar.log2 b)).sub one_div_block_tendsto)
  simpa only [sub_zero, one_mul] using le_of_tendsto_of_tendsto' hl T.h_tendsto_hInf
    (fun n => entropy_of_decay_block T R b hR hb hb' n (hw n))

end Noncomputability.Advances
end
end


