-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a195422
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:49.408733+00:00
-- url     : https://prove2.me/submissions/54093a23-59ae-4cd4-a88d-c86c3863088b

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Sublemma_Rem_oeis_a195422

set_option autoImplicit false

open Problem

/-!
# Two recurrences for the cyclic permanent sequence A195422

The rational factorial-binomial sum is used directly. Reverse the summation
index, express three downward shifts as rational multiples of a common term,
and telescope their linear combination. Both endpoints vanish. A shifted
linear combination of the resulting recurrence gives the second one.

Sources: OEIS A195422 (https://oeis.org/A195422) lists the conjectures of
R. J. Mathar. The recurrences also follow from Kaplansky and Riordan,
The probleme des menages (1946), p. 121, equations (25) and (31).
The formal proof below constructs a rational telescoping certificate.
-/

namespace Perm195

/-- The reversed summand, extended by zero beyond its natural support. -/
def term (n j : ℕ) : ℚ := if j≤n then
  (-2:ℚ)^(n-j) * (2*(n:ℚ)) * ((n+j-1).factorial:ℚ) * (j.factorial:ℚ) /
    (((n-j).factorial:ℚ)*((2*j).factorial:ℚ))
  else 0

def prev (x y : ℚ) : ℚ := -((x-1)*(x-y))/(2*x*(x+y-1))

def forward (x y : ℚ) : ℚ := -(x^2-y^2)/(4*(2*y+1))

open Finset

private theorem fact_pos_q (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos n).ne'

private theorem fact_pred_q {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℚ) = (n : ℚ) * ((n-1).factorial : ℚ) := by
  cases n with
  | zero => omega
  | succ k => simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]

theorem source_sum (n : ℕ) (hn : 0 < n) :
    Problem.a n = ∑ j ∈ range (n+1), term n j := by
  unfold Problem.a
  rw [← sum_range_reflect _ (n+1)]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := by simpa using hj
  have hp : 0 < n+j := by omega
  have hp' : ((n+j:ℕ):ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Nat.add_sub_cancel, show 2*n-(n-j)=n+j by omega,
    show n-(n-j)=j by omega, term, if_pos h]
  rw [Nat.cast_choose ℚ (show n-j≤n+j by omega), show n+j-(n-j)=2*j by omega,
    fact_pred_q hp]
  field_simp [fact_pos_q, hp']

theorem term_next (n j : ℕ) (hj : j ≤ n) :
    term n (j+1) = (-(((n:ℚ)^2 - (j:ℚ)^2)) / (4*(2*(j:ℚ)+1))) * term n j := by
  rcases hj.eq_or_lt with rfl | hj
  · simp [term]
  · obtain ⟨k,hk⟩ : ∃ k, n = j+k+1 := ⟨n-(j+1),by omega⟩
    subst n
    simp only [term, if_pos (show j+1 ≤ j+k+1 by omega), if_pos (show j ≤ j+k+1 by omega),
      show j+k+1-(j+1)=k by omega, show j+k+1-j=k+1 by omega,
      show j+k+1+(j+1)-1=(j+k+1)+j by omega,
      show 2*(j+1)=(2*j+1)+1 by omega]
    rw [fact_pred_q (show 0 < j+k+1+j by omega), pow_succ (-2 : ℚ) k]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp [fact_pos_q]
    ring

/-- The downward ratio includes the vanishing boundary term j=n and the
zero extension for j>n, so all shifts can be summed over the same range. -/
theorem term_prev (n j : ℕ) (hn : 2≤n) :
    term (n-1) j = prev n j * term n j := by
  by_cases hj : j<n
  · let u := n-1-j
    let v := n-1+j-1
    have h₁ : n-j=u+1 := by dsimp [u]; omega
    have h₂ : n+j-1=v+1 := by dsimp [v]; omega
    have hu : ((u:ℕ):ℚ)+1=(n:ℚ)-j := by
      have h : u+1+j=n := by dsimp [u]; omega
      exact_mod_cast (show (u:ℤ)+1=n-(j:ℤ) by omega)
    have hv : ((v:ℕ):ℚ)+1=(n:ℚ)+j-1 := by
      exact_mod_cast (show (v:ℤ)+1=(n:ℤ)+j-1 by dsimp [v]; omega)
    have hp₁ : (u.factorial:ℚ)≠0 := by positivity
    have hp₂ : ((2*j).factorial:ℚ)≠0 := by positivity
    have hp₃ : (n:ℚ)≠0 := by positivity
    have hp₄ : (n:ℚ)+j-1≠0 := by rw [←hv]; positivity
    have hp₅ : (n:ℚ)-j≠0 := by rw [←hu]; positivity
    simp only [term,if_pos (by omega : j≤n-1),if_pos (by omega : j≤n),prev,
      Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    change (-2:ℚ)^u*(2*((n:ℚ)-1))*(v.factorial:ℚ)*(j.factorial:ℚ) /
      ((u.factorial:ℚ)*((2*j).factorial:ℚ)) = _
    rw [h₁,h₂,pow_succ,Nat.factorial_succ v,Nat.factorial_succ u]
    push_cast
    rw [hu,hv]
    field_simp
  · by_cases h : j=n
    · subst j
      simp [term,prev,show ¬n≤n-1 by omega]
    · simp [term,show ¬j≤n-1 by omega,show ¬j≤n by omega]

/-- The rational multiplier whose forward difference gives the third-order recurrence. -/
def cert (x y : ℚ) : ℚ :=
  y*(2*y-1)*(x-2)*(2*x-2)*(2*x-3) /
    (x*(x+y-1)*(x+y-2)*(x+y-3))

theorem telescoping_algebra (x y : ℚ) (hx : 4 ≤ x) (hy : 0 ≤ y) :
    (-x+2) + (x^2-4*x+6) * prev x y +
      2*(x^2-2*x+3) * (prev (x-1) y * prev x y) +
      8*(x-1) * (prev (x-2) y * (prev (x-1) y * prev x y)) =
    forward x y * cert x (y+1) - cert x y := by
  unfold prev forward cert
  field_simp (disch := first | positivity | linarith)
  ring

open Problem (a)

theorem sum_padded (n m : ℕ) (hm : 0 < m) (h : m≤n) :
    a m = ∑ j ∈ range (n+1), term m j := by
  rw [source_sum m hm]
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro j _ hmiss
  have hj : ¬ j ≤ m := by simpa using hmiss
  simp [term,hj]

theorem local_step (n j : ℕ) (hn : 4≤n) (hj : j≤n) :
    (-(n:ℚ)+2)*term n j+((n:ℚ)^2-4*n+6)*term (n-1) j+
      2*((n:ℚ)^2-2*n+3)*term (n-2) j+8*((n:ℚ)-1)*term (n-3) j =
      cert n ((j:ℚ)+1)*term n (j+1)-cert n j*term n j := by
  have e₂ : term (n-2) j=prev ((n:ℚ)-1) j*term (n-1) j := by
    simpa only [show n-1-1=n-2 by omega,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
      using term_prev (n-1) j (by omega)
  have e₃ : term (n-3) j=prev ((n:ℚ)-2) j*term (n-2) j := by
    simpa only [show n-2-1=n-3 by omega,Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
      using term_prev (n-2) j (by omega)
  have ff : term n (j+1)=forward n j*term n j := term_next n j hj
  rw [e₃,e₂,term_prev n j (by omega),ff]
  linear_combination term n j * telescoping_algebra (n:ℚ) (j:ℚ) (by exact_mod_cast hn) (by positivity)

theorem order_three (n : ℕ) (hn : 4≤n) :
    (-(n:ℚ)+2)*a n+((n:ℚ)^2-4*n+6)*a (n-1)+
    2*((n:ℚ)^2-2*n+3)*a (n-2)+8*((n:ℚ)-1)*a (n-3)=0 := by
  let G (j : ℕ) := cert n j * term n j
  calc
    _ = ∑ j ∈ range (n+1), (G (j+1) - G j) := by
      simp (disch := omega) only [sum_padded n, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      simpa only [G, Nat.cast_add, Nat.cast_one] using local_step n j hn (by simpa using hj)
    _ = 0 := by rw [sum_range_sub]; simp [G, term, cert]

end Perm195

open Perm195 in
theorem solution :
    (∀ n : ℕ, 4 ≤ n →
      (-(n : ℚ) + 2) * a n + ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) * a (n - 1) +
        2 * ((n : ℚ) ^ 2 - 2 * (n : ℚ) + 3) * a (n - 2) + 8 * ((n : ℚ) - 1) * a (n - 3) = 0) ∧
    (∀ n : ℕ, 5 ≤ n →
      a n - (n : ℚ) * a (n - 1) - 8 * a (n - 2) + 4 * ((n : ℚ) - 4) * a (n - 3) + 16 * a (n - 4) = 0) := by
  refine ⟨order_three, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h := order_three (m + 5) (by omega)
  have k := order_three (m + 4) (by omega)
  apply (mul_eq_zero.mp ?_).resolve_left (by positivity : (m : ℚ) + 3 ≠ 0)
  push_cast at h k ⊢
  linear_combination 2 * k - h
