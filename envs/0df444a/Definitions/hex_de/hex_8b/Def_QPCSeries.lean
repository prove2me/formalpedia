-- Prove2me | Definitions.hex_de.hex_8b.Def_QPCSeries
-- name    : QPCSeries
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:39:29.786789+00:00
-- url     : https://prove2.me/theorems/de8bf0d8-63ef-5ddd-84b0-a2895dda4d29
-- title:
--   Resolvent expansions and cyclic word coefficients
-- statement:
--   A finite difference of resolvents extracts an ordered matrix word. Bounds on the Neumann series tail and the restoration of marked edges give a uniform approximation for every admissible memory dimension.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.CycleRestore, Positivity.Neumann, Positivity.Difference, Positivity.Estimate, Positivity.Bundle.

import Definitions.hex_50.hex_0b.Def_QPCCycles
import Definitions.hex_ec.hex_a9.Def_QPCGames
import Definitions.hex_35.hex_5c.Def_QPCSearch
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/- Positivity.CycleRestore -/
section
/-!
# Uniform error for restoring the omitted endpoint vectors

Every surviving word has two endpoint vectors and exactly `k` matrix
factors. The estimate uses their Euclidean operator bounds and the
factorial count of orders, so it is independent of the memory dimension.
-/

noncomputable section
namespace CapacityPositivity.Cycle

open FilterVector
open scoped Matrix
variable {n : ℕ} {M : Type} [Fintype M] [DecidableEq M]
  (A : Fin n → Matrix M M ℂ) (v w : Fin n → M → ℂ)

theorem product_bound (hA : ∀ i x, length (A i *ᵥ x) ≤ 2 * length x)
    (l : List (Fin n)) (x : M → ℂ) :
    length ((l.map A).prod *ᵥ x) ≤ 2 ^ l.length * length x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, List.length_cons, pow_succ',
      mul_assoc]
    exact (hA a _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem contribution_bound {V W : ℝ} {k : ℕ} (hk : k+2 = n) (hV : 0 ≤ V)
    (hv : ∀ i, length (v i) ≤ V) (hw : ∀ i, length (w i) ≤ W)
    (hA : ∀ i x, length (A i *ᵥ x) ≤ 2 * length x)
    (l : List (Fin n)) (hl : l ∈ orders (List.finRange n)) :
    |contribution A v w l| ≤ 2^k * V * W := by
  have hs := (mem_orders.mp hl).length_eq.trans List.length_finRange
  match l with
  | [] | [_] => simp only [List.length_nil, List.length_cons] at hs; omega
  | i :: j :: t =>
    have ht : t.length = k := by simp only [List.length_cons] at hs; omega
    have hu := product_bound A hA t (w j)
    rw [ht] at hu
    calc
      _ ≤ length (v i) * length ((t.map A).prod *ᵥ w j) := pair_bound _ _
      _ ≤ V * (2^k * W) := mul_le_mul (hv i)
        (hu.trans (mul_le_mul_of_nonneg_left (hw j) (by positivity))) (length_nonneg _) hV
      _ = _ := by ring

/-- The estimate before rescaling the two endpoint bounds. -/
theorem coefficient_bound {V W : ℝ} {k : ℕ} (hk : k+2 = n) (hV : 0 ≤ V)
    (hv : ∀ i, length (v i) ≤ V) (hw : ∀ i, length (w i) ≤ W)
    (hA : ∀ i x, length (A i *ᵥ x) ≤ 2 * length x) :
    |difference (powerValue A v w k)| ≤ (n.factorial : ℝ) * 2^k * V * W := by
  rw [power_orders A v w hk]
  calc
    _ ≤ ∑ l ∈ orders (List.finRange n), |contribution A v w l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ orders (List.finRange n), 2^k * V * W :=
      Finset.sum_le_sum (contribution_bound A v w hk hV hv hw hA)
    _ = _ := by rw [Finset.sum_const, all_orders_card, nsmul_eq_mul]; ring

private theorem restore_entry (l : List (Fin n)) :
    contribution A (v+w) (v+w) l - contribution A v v l =
      contribution A v w l + contribution A w v l + contribution A w w l := by
  match l with
  | [] | [_] => simp [contribution]
  | i :: j :: t =>
    simp only [contribution, Pi.add_apply, star_add, add_dotProduct, Matrix.mulVec_add,
      dotProduct_add, Complex.add_re]
    ring

theorem restore_identity {k : ℕ} (hk : k+2 = n) :
    difference (powerValue A (v+w) (v+w) k) - difference (powerValue A v v k) =
      difference (powerValue A v w k) + difference (powerValue A w v k) +
        difference (powerValue A w w k) := by
  simp_rw [power_orders _ _ _ hk]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => restore_entry A v w l

/-- Restoring the endpoint vector adds two mixed terms and one quadratic
term. The formula also covers vanishing retained or omitted vectors. -/
theorem restore {V R : ℝ} {k : ℕ} (hk : k+2 = n) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (hv : ∀ i, length (v i) ≤ 2*V) (hw : ∀ i, length (w i) ≤ 2*R)
    (hA : ∀ i x, length (A i *ᵥ x) ≤ 2 * length x) :
    |difference (powerValue A (v+w) (v+w) k) - difference (powerValue A v v k)| ≤
      (n.factorial : ℝ) * 2^n * (2*V*R + R^2) := by
  rw [restore_identity A v w hk]
  have h₁ : 0 ≤ 2*V := by positivity
  have h₂ : 0 ≤ 2*R := by positivity
  have he : (2 : ℝ)^n = 2^k * 4 := by rw [← hk, pow_add]; norm_num
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add
    (coefficient_bound A v w hk h₁ hv hw hA)
    (coefficient_bound A w v hk h₂ hw hv hA)))
    (coefficient_bound A w w hk h₂ hw hw hA)).trans ?_
  rw [he]
  exact le_of_eq (by ring)

end CapacityPositivity.Cycle
end
end

/- Positivity.Neumann -/
section
/-!
# A finite resolvent expansion with an explicit error

The equation already supplies a solution. A norm bound on the perturbation
bounds that solution and hence the exact last term of the finite expansion.
The estimate uses no dimension or spectral gap.
-/

noncomputable section
namespace CapacityPositivity.Neumann

open Matrix FilterVector
open scoped ComplexOrder

variable {M : Type} [Fintype M]

theorem pair_smul_left (c : ℝ) (v w : M → ℂ) : pair (c • v) w = c * pair v w := by
  rw [pair, star_smul, star_trivial, smul_dotProduct, Complex.smul_re, smul_eq_mul]
  rfl

theorem pair_smul_right (c : ℝ) (v w : M → ℂ) : pair v (c • w) = c * pair v w := by
  rw [pair, dotProduct_smul, Complex.smul_re, smul_eq_mul]
  rfl

variable [DecidableEq M] (A : Matrix M M ℂ) (z y : M → ℂ) {h b : ℝ}

theorem power_bound (hb : 0 ≤ b) (ha : ∀ x, length (A *ᵥ x) ≤ b * length x) (m : ℕ) :
    length ((A^m) *ᵥ y) ≤ b^m * length y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
    exact (ha _).trans (mul_le_mul_of_nonneg_left ih hb)

private theorem step (he : (1 + h • A) *ᵥ y = h • z) :
    y = h • z - h • (A *ᵥ y) := by
  rw [add_mulVec, one_mulVec, smul_mulVec] at he
  exact eq_sub_of_add_eq he

theorem solution_bound (hh : 0 ≤ h) (ht : h*b ≤ 1/2)
    (ha : ∀ x, length (A *ᵥ x) ≤ b * length x)
    (he : (1 + h • A) *ᵥ y = h • z) :
    length y ≤ 2*h*length z := by
  have hy : length y ≤ h * length z + h * length (A *ᵥ y) := by
    calc
      _ = length (h • z + (-h) • (A *ᵥ y)) := by
        rw [neg_smul, ← sub_eq_add_neg, ← step A z y he]
      _ ≤ _ := by
        simpa only [length_smul, abs_neg, abs_of_nonneg hh] using
          length_add (h • z) ((-h) • (A *ᵥ y))
  linarith [mul_le_mul_of_nonneg_left (ha y) hh,
    mul_le_mul_of_nonneg_right ht (length_nonneg y)]

def truncation (h : ℝ) (m : ℕ) :=
  ∑ k ∈ Finset.range m, h^2 * (-h)^k * pair z ((A^k) *ᵥ z)

theorem expansion (he : (1 + h • A) *ᵥ y = h • z) (m : ℕ) :
    pair (h • z) y = truncation A z h m + h * (-h)^m * pair z ((A^m) *ᵥ y) := by
  induction m with
  | zero => simp [truncation, pair_smul_left]
  | succ m ih =>
    have hi : pair z ((A^m) *ᵥ y) = h * pair z ((A^m) *ᵥ z) -
        h * pair z ((A^(m+1)) *ᵥ y) := by
      conv => lhs; rw [step A z y he]
      rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, pow_succ, pair_sub_right,
        pair_smul_right, pair_smul_right]
    rw [ih, hi, truncation, truncation, Finset.sum_range_succ, pow_succ (-h)]
    ring

theorem error (hh : 0 ≤ h) (hb : 0 ≤ b) (ht : h*b ≤ 1/2)
    (ha : ∀ x, length (A *ᵥ x) ≤ b * length x)
    (he : (1 + h • A) *ᵥ y = h • z) (m : ℕ) :
    |pair (h • z) y - truncation A z h m| ≤
      2 * h^(m+2) * b^m * length z ^ 2 := by
  rw [expansion A z y he m, add_sub_cancel_left, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_of_nonneg hh]
  have hz := length_nonneg z
  have hy := solution_bound A z y hh ht ha he
  calc
    _ ≤ h * h^m * (length z * (b^m * (2*h*length z))) :=
      mul_le_mul_of_nonneg_left ((pair_bound _ _).trans
        (mul_le_mul_of_nonneg_left ((power_bound A y hb ha m).trans
          (mul_le_mul_of_nonneg_left hy (pow_nonneg hb _))) hz)) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem divided_error (hh : 0 < h) (hb : 0 ≤ b) (ht : h*b ≤ 1/2)
    (ha : ∀ x, length (A *ᵥ x) ≤ b * length x)
    (he : (1 + h • A) *ᵥ y = h • z) (k : ℕ) :
    |(pair (h • z) y - truncation A z h (k+1)) / h^(k+2)| ≤
      2 * h * b^(k+1) * length z ^ 2 := by
  rw [abs_div, abs_of_pos (pow_pos hh _), div_le_iff₀ (pow_pos hh _)]
  apply (error A z y hh.le hb ht ha he (k+1)).trans
  rw [show k+1+2 = (k+2)+1 by omega, pow_succ h]
  exact le_of_eq (by ring)

end CapacityPositivity.Neumann
end
end

/- Positivity.Difference -/
section
/-!
# Extracting a multilinear coefficient with finite differences

Each evaluation switches on a subset of the edges. Inclusion-exclusion
removes all terms of degree below the number of edges. The error after
division by the step size is bounded by a multiple of the step size.
-/

noncomputable section
namespace CapacityPositivity.Cycle

open Matrix FilterVector Neumann
open scoped ComplexOrder

variable {n k : ℕ} {M : Type} [Fintype M] [DecidableEq M]

theorem difference_le {f g : Finset (Fin n) → ℝ} (h : ℝ) {B : ℝ}
    (he : ∀ S, |(f S - g S) / h| ≤ B) :
    |difference f / h - difference g / h| ≤ 2^n * B := by
  rw [difference, difference, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  calc
    _ ≤ ∑ _ : Finset (Fin n), B :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => by
        rw [← mul_sub, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact he S)
    _ = _ := by simp [Fintype.card_finset]

variable (A : Fin n → Matrix M M ℂ) (v : Fin n → M → ℂ)

def approx (h : ℝ) (k : ℕ) (S : Finset (Fin n)) :=
  truncation (∑ i ∈ S, A i) (∑ i ∈ S, v i) h (k+1)

theorem difference_approx (hk : k+2 = n) {h : ℝ} (hh : 0 < h) :
    difference (approx A v h k) / h^n =
      (-1)^k * difference (powerValue A v v k) := by
  have he : difference (approx A v h k) =
      ∑ j ∈ Finset.range (k+1), h^2 * (-h)^j * difference (powerValue A v v j) := by
    simp only [difference, approx, truncation, powerValue, pair, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => by ring
  have hzero (j : ℕ) (hj : j ∈ Finset.range k) :
      h^2 * (-h)^j * difference (powerValue A v v j) = 0 := by
    rw [power_below _ _ _ (by rw [Finset.mem_range] at hj; omega), mul_zero]
  rw [he, Finset.sum_range_succ, Finset.sum_eq_zero hzero, zero_add, show h^n = h^(k+2) from congrArg (h^·) hk.symm,
    div_eq_iff (pow_pos hh _).ne', pow_add, neg_eq_neg_one_mul h, mul_pow]
  ring

omit [DecidableEq M] in
theorem length_subset (S : Finset (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ i, length (v i) ≤ r) :
    length (∑ i ∈ S, v i) ≤ (n : ℝ) * r := by
  have he : length (∑ i ∈ S, v i) ≤ (S.card : ℝ) * r := by
    induction S using Finset.induction_on with
    | empty => simp [length]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      exact (length_add _ _).trans (by linarith [hv a])
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (S.card_le_univ.trans_eq (Fintype.card_fin n))) hr)

omit [DecidableEq M] in
theorem sum_bound (S : Finset (Fin n))
    (ha : ∀ i x, length (A i *ᵥ x) ≤ 2 * length x) (x : M → ℂ) :
    length ((∑ i ∈ S, A i) *ᵥ x) ≤ 2 * n * length x := by
  rw [Matrix.sum_mulVec, mul_comm (2 : ℝ) n, mul_assoc]
  exact length_subset _ _ (mul_nonneg (by norm_num) (length_nonneg _)) fun i => ha i x

/-- A bound depending on the number of edges alone. -/
def cost (n : ℕ) := 2^n * 2 * (2*n)^(n-1) * (2*n)^2

theorem difference_error (hk : k+2 = n) {h r : ℝ} (hh : 0 < h) (ht : h * (2*n) ≤ 1/2)
    (hr : 0 ≤ r) (ha : ∀ i x, length (A i *ᵥ x) ≤ 2 * length x)
    (hv : ∀ i, length (v i) ≤ 2*r) (f : Finset (Fin n) → ℝ)
    (he : ∀ S, ∃ y, (1 + h • (∑ i ∈ S, A i)) *ᵥ y = h • (∑ i ∈ S, v i) ∧
      f S = pair (h • (∑ i ∈ S, v i)) y) :
    |difference f / h^n - (-1)^k * difference (powerValue A v v k)| ≤
      (cost n : ℝ) * h * r^2 := by
  rw [← difference_approx A v hk hh]
  apply le_trans (b := 2^n * (2*h*(2*(n:ℝ))^(k+1) * ((n:ℝ) * (2*r))^2))
  · apply difference_le
    intro S
    obtain ⟨y,hy,hf⟩ := he S
    rw [hf, show h^n = h^(k+2) from congrArg (h^·) hk.symm]
    exact (divided_error _ _ y hh (by positivity) ht (sum_bound A S ha) hy k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (length_nonneg _)
        (length_subset v S (by positivity) hv) _) (by positivity))
  · rw [cost, show n-1 = k+1 by omega]
    push_cast
    exact le_of_eq (by ring)

end CapacityPositivity.Cycle
end
end

/- Positivity.Estimate -/
section
/-!
# Uniform error of one cycle

The leading coefficient is computed with only the two marked endpoints.
The input to a physical preparation also includes the other endpoints.
We pay for them with the factorial estimate, and for the tail with a
finite resolvent estimate. Neither estimate depends on the memory size.
-/

noncomputable section
namespace CapacityPositivity.Cycle

open FilterVector
open scoped Matrix

def budget (n : ℕ) : ℕ := n.factorial * 2^n + 2 * cost n

def remainder (h V R : ℝ) := 2*V*R + R^2 + h*(V^2+R^2)

theorem remainder_nonneg {h V R : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ V) (hr : 0 ≤ R) :
    0 ≤ remainder h V R := by unfold remainder; positivity

variable {n k : ℕ} {M : Type} [Fintype M] [DecidableEq M]

/-- A value given by a solution, for each subset of the active edges. -/
def Evaluates (A : Fin n → Matrix M M ℂ) (v : Fin n → M → ℂ)
    (h : ℝ) (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S, ∃ y, (1 + h • (∑ i ∈ S, A i)) *ᵥ y = h • (∑ i ∈ S, v i) ∧
    f S = pair (h • (∑ i ∈ S, v i)) y

def estimate (h : ℝ) (f : Finset (Fin n) → ℝ) :=
  (-1:ℝ)^(n-2) * (difference f / h^n)

theorem estimate_bound (A : Fin n → Matrix M M ℂ) (v w : Fin n → M → ℂ)
    {V R h : ℝ} (hk : k+2 = n) (hh : 0 < h) (ht : h * (2*n) ≤ 1/2)
    (hV : 0 ≤ V) (hR : 0 ≤ R) (hv : ∀ i, length (v i) ≤ 2*V)
    (hw : ∀ i, length (w i) ≤ 2*R) (ha : ∀ i x, length (A i *ᵥ x) ≤ 2 * length x)
    {f : Finset (Fin n) → ℝ} (he : Evaluates A (v+w) h f) :
    |estimate h f - difference (powerValue A v v k)| ≤
      (budget n : ℝ) * remainder h V R := by
  have hsum (i : Fin n) : length ((v+w) i) ≤ 2*(V+R) :=
    (length_add (v i) (w i)).trans (by linarith [hv i, hw i])
  have ht' := difference_error A (v+w) hk hh ht (add_nonneg hV hR) ha hsum f he
  have herr : |estimate h f - difference (powerValue A (v+w) (v+w) k)| ≤
      (cost n : ℝ) * h * (V+R)^2 := by
    have e : (-1:ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
    rw [estimate, show n-2 = k by omega,
      show (-1:ℝ)^k * (difference f / h^n) - difference (powerValue A (v+w) (v+w) k) =
        (-1:ℝ)^k * (difference f / h^n - (-1)^k * difference (powerValue A (v+w) (v+w) k))
        by rw [mul_sub, ← mul_assoc, e, one_mul], abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    exact ht'
  apply (abs_sub_le _ (difference (powerValue A (v+w) (v+w) k)) _).trans
  apply (add_le_add herr (restore A v w hk hV hR hv hw ha)).trans
  have h1 : (V+R)^2 ≤ 2*(V^2+R^2) := by nlinarith [sq_nonneg (V-R)]
  have h2 : 2*V*R+R^2 ≤ remainder h V R := le_add_of_nonneg_right (by positivity)
  have h3 : h*(V+R)^2 ≤ 2 * remainder h V R := by
    unfold remainder
    nlinarith [mul_le_mul_of_nonneg_left h1 hh.le, mul_nonneg hV hR, sq_nonneg R]
  rw [budget]
  push_cast
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n.factorial : ℝ) * 2^n)
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (cost n : ℝ))
  linarith only [h4,h5]

theorem estimate_scaled (A : Fin n → Matrix M M ℂ) (v w : Fin n → M → ℂ)
    {V R h : ℝ} (hk : k+2 = n) (hh : 0 < h) (ht : h * (2*n) ≤ 1/2)
    (hV : 0 ≤ V) (hR : 0 ≤ R) (hv : ∀ i, length (v i) ≤ 2*V)
    (hw : ∀ i, length (w i) ≤ 2*R) (ha : ∀ i x, length (A i *ᵥ x) ≤ 2 * length x)
    {f : Finset (Fin n) → ℝ} (he : Evaluates A (v+w) h f)
    {c T : ℝ} (hc : 1 ≤ c) (htarget : difference (powerValue A v v k) = c * T) :
    |estimate h f / c - T| ≤ (budget n : ℝ) * remainder h V R := by
  have h := estimate_bound A v w hk hh ht hV hR hv hw ha he
  rw [htarget] at h
  have hc' := zero_lt_one.trans_le hc
  rw [div_sub' hc'.ne', abs_div, abs_of_pos hc']
  exact (div_le_self (abs_nonneg _) hc).trans h

end CapacityPositivity.Cycle
end
end

/- Positivity.Bundle -/
section
/-!
# Matrix coordinates grouped by output and memory

We list the output indices first and the memory indices second, using
row before column in each pair. This order makes both the trace and
the Sylvester equation factor across the two systems.
-/

noncomputable section
namespace CapacityPositivity.Bundle

open Matrix
open scoped Kronecker

variable {O L M I : Type}

def flat (X : Matrix O O ℂ) : O × O → ℂ := fun p => X p.1 p.2

def tensor (X : Matrix O O ℂ) (v : L → ℂ) : (O × O) × L → ℂ :=
  fun p => flat X p.1 * v p.2

def group (X : Matrix (O × L) (O × L) ℂ) : (O × O) × L × L → ℂ :=
  fun p => X (p.1.1,p.2.1) (p.1.2,p.2.2)

def left [DecidableEq O] (D : Matrix O O ℂ) := D ⊗ₖ (1 : Matrix O O ℂ)
def right [DecidableEq O] (D : Matrix O O ℂ) := (1 : Matrix O O ℂ) ⊗ₖ Dᵀ

theorem group_kron (X : Matrix O O ℂ) (Y : Matrix L L ℂ) :
    group (X ⊗ₖ Y) = tensor X (flat Y) := rfl

theorem group_add (X Y : Matrix (O × L) (O × L) ℂ) :
    group (X + Y) = group X + group Y := rfl

theorem group_smul (c : ℝ) (X : Matrix (O × L) (O × L) ℂ) :
    group (c • X) = c • group X := rfl

theorem group_sum [Fintype I] (X : I → Matrix (O × L) (O × L) ℂ) :
    group (∑ i, X i) = ∑ i, group (X i) := by
  funext p
  simp only [group, Matrix.sum_apply, Finset.sum_apply]

theorem pure_add (X Y : Matrix O O ℂ) (v : L → ℂ) :
    tensor (X + Y) v = tensor X v + tensor Y v := by
  funext p
  exact add_mul _ _ _

theorem pure_add_right (X : Matrix O O ℂ) (v w : L → ℂ) :
    tensor X (v + w) = tensor X v + tensor X w := by
  funext p
  exact mul_add _ _ _

theorem pure_sub_right (X : Matrix O O ℂ) (v w : L → ℂ) :
    tensor X (v - w) = tensor X v - tensor X w := by
  funext p
  exact mul_sub _ _ _

theorem pure_sum [Fintype I] (X : Matrix O O ℂ) (v : I → L → ℂ) :
    tensor X (∑ i, v i) = ∑ i, tensor X (v i) := by
  funext p
  simp only [tensor, Finset.sum_apply, Finset.mul_sum]

variable [Fintype O] [Fintype L]

theorem pure_dot (X Y : Matrix O O ℂ) (v w : L → ℂ) :
    star (tensor X v) ⬝ᵥ tensor Y w = (Xᴴ * Y).trace * (star v ⬝ᵥ w) := by
  simp only [dotProduct, Fintype.sum_prod_type, tensor, flat, Pi.star_apply, star_mul,
    Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem group_dot (X Y : Matrix (O × L) (O × L) ℂ) :
    star (group X) ⬝ᵥ group Y = (Xᴴ * Y).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, group, Pi.star_apply,
    Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  exact Finset.sum_comm

variable [DecidableEq O] [DecidableEq L]

omit [DecidableEq L] in
theorem left_pure (D X : Matrix O O ℂ) (A : Matrix L L ℂ) (v : L → ℂ) :
    (left D ⊗ₖ A) *ᵥ tensor X v = tensor (D * X) (A *ᵥ v) := by
  funext ⟨⟨a,b⟩,l⟩
  simp [left, mulVec, dotProduct, tensor, flat, Fintype.sum_prod_type,
    Matrix.one_apply, Matrix.mul_apply, ite_mul, mul_ite, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq L] in
theorem right_pure (D X : Matrix O O ℂ) (B : Matrix L L ℂ) (v : L → ℂ) :
    (right D ⊗ₖ B) *ᵥ tensor X v = tensor (X * D) (B *ᵥ v) := by
  funext ⟨⟨a,b⟩,l⟩
  simp [right, mulVec, dotProduct, tensor, flat, Fintype.sum_prod_type,
    Matrix.one_apply, Matrix.mul_apply, ite_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq L] in
theorem one_pure (X : Matrix O O ℂ) (A : Matrix L L ℂ) (v : L → ℂ) :
    ((1 : Matrix (O × O) (O × O) ℂ) ⊗ₖ A) *ᵥ tensor X v = tensor X (A *ᵥ v) := by
  simpa only [left, one_kronecker_one, Matrix.one_mul] using left_pure 1 X A v

theorem group_left (D : Matrix O O ℂ) (A : Matrix L L ℂ)
    (X : Matrix (O × L) (O × L) ℂ) :
    group ((D ⊗ₖ A) * X) = (left D ⊗ₖ left A) *ᵥ group X := by
  funext ⟨⟨a,b⟩,l,r⟩
  simp [group, left, Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, mul_ite]

theorem group_right (D : Matrix O O ℂ) (A : Matrix L L ℂ)
    (X : Matrix (O × L) (O × L) ℂ) :
    group (X * (D ⊗ₖ A)) = (right D ⊗ₖ right A) *ᵥ group X := by
  funext ⟨⟨a,b⟩,l,r⟩
  simp [group, right, Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, mul_ite, mul_comm]

end CapacityPositivity.Bundle
end
end

/- Positivity.CycleBundle -/
section
/-!
# Cycle coefficients in the output and memory tensor coordinates

Move the outermost matrix factor to the first vector in the scalar
product. Its left and right parts append the next edge to the corresponding
trace list. The operator on the memory stays in its original order.
-/

noncomputable section
namespace CapacityPositivity.Cycle
open scoped Matrix Kronecker

variable {n : ℕ} [NeZero n] {M : Type} [Fintype M] [DecidableEq M]
  (A B : Fin n → Matrix M M ℂ)

def factor (e : Fin n) :=
  Bundle.left (adj e) ⊗ₖ A e + Bundle.right (adj e) ⊗ₖ B e

def term (a b : Fin n) (w : List (Fin n)) (v u : M → ℂ) : ℂ :=
  star (Bundle.tensor (adj a) v) ⬝ᵥ (((w.map (factor A B)).prod) *ᵥ Bundle.tensor (adj b) u)

private theorem move_factor {I : Type} [Fintype I] (X : Matrix I I ℂ) (v u : I → ℂ) :
    star v ⬝ᵥ (X *ᵥ u) = star (Xᴴ *ᵥ v) ⬝ᵥ u := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private theorem left_adj (e : Fin n) : (Bundle.left (adj e))ᴴ = Bundle.left (adj e) := by
  rw [Bundle.left, Matrix.conjTranspose_kronecker, adj_conjTranspose, Matrix.conjTranspose_one]

private theorem right_adj (e : Fin n) : (Bundle.right (adj e))ᴴ = Bundle.right (adj e) := by
  rw [Bundle.right, adj_transpose, Matrix.conjTranspose_kronecker, adj_conjTranspose,
    Matrix.conjTranspose_one]

private def seed (X Y : Matrix (Fin n) (Fin n) ℂ) (l r : List (Fin n)) : Matrix M M ℂ :=
  algebraMap ℂ (Matrix M M ℂ) (Xᴴ * word l * Y * (word r)ᵀ).trace

private theorem seed_left (X Y : Matrix (Fin n) (Fin n) ℂ) (e : Fin n) :
    (fun l r => seed (M := M) X Y (e::l) r) = seed (adj e * X) Y := by
  funext l r
  rw [seed, seed, word_cons, Matrix.conjTranspose_mul, adj_conjTranspose,
    Matrix.mul_assoc Xᴴ (adj e)]

private theorem seed_right (X Y : Matrix (Fin n) (Fin n) ℂ) (e : Fin n) :
    (fun l r => seed (M := M) X Y l (e::r)) = seed (X * adj e) Y := by
  funext l r
  rw [seed, seed, word_cons, Matrix.transpose_mul, adj_transpose, Matrix.conjTranspose_mul,
    adj_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (adj e)]
  simp only [Matrix.mul_assoc]

private theorem expansion (w : List (Fin n)) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (v u : M → ℂ) :
    star (Bundle.tensor X v) ⬝ᵥ (((w.map (factor A B)).prod) *ᵥ Bundle.tensor Y u) =
      star v ⬝ᵥ (expand A B w (seed X Y) *ᵥ u) := by
  induction w generalizing X v with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_mulVec, Bundle.pure_dot, expand, seed,
      word_nil, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
  | cons e w ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, factor, Matrix.add_mulVec,
      dotProduct_add, move_factor (Bundle.left (adj e) ⊗ₖ A e),
      move_factor (Bundle.right (adj e) ⊗ₖ B e), Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, left_adj, right_adj, Bundle.left_pure, Bundle.right_pure,
      ih, ih, expand, seed_left, seed_right, Matrix.add_mulVec, dotProduct_add,
      ← move_factor (A e), ← move_factor (B e), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The side expansion computes the actual tensor-space scalar product. -/
theorem term_eq (a b : Fin n) (w : List (Fin n)) (v u : M → ℂ) :
    term A B a b w v u = star v ⬝ᵥ (routed A B a b w *ᵥ u) := by
  rw [term, expansion, routed]
  have h : seed (M := M) (adj a) (adj b) =
      (fun l r => algebraMap ℂ (Matrix M M ℂ) (marked a b l r).trace) := by
    funext l r
    rw [seed, adj_conjTranspose, marked]
  rw [h]

private def quad (v : M → ℂ) : Matrix M M ℂ →+ ℂ where
  toFun X := star v ⬝ᵥ (X *ᵥ v)
  map_zero' := by simp
  map_add' _ _ := by rw [Matrix.add_mulVec, dotProduct_add]

private theorem pair_sum (a b : Fin n) (w : List (Fin n)) (v : M → ℂ) :
    (∑ u ∈ orders w, (term A B a b u v v + term A B b a u v v)) =
      quad v (∑ u ∈ orders w, (routed A B a b u + routed A B b a u)) := by
  simp only [map_sum, map_add, term_eq]
  rfl

omit [NeZero n] in
private theorem reverse_prod (hA : ∀ e, (A e).IsHermitian) (w : List (Fin n)) :
    (w.reverse.map A).prod = (w.map A).prodᴴ := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.prod_cons,
      Matrix.conjTranspose_mul, (hA e).eq]

omit [DecidableEq M] in
private theorem quad_adj (v : M → ℂ) (X : Matrix M M ℂ) : (quad v Xᴴ).re = (quad v X).re := by
  change (star v ⬝ᵥ (Xᴴ *ᵥ v)).re = (star v ⬝ᵥ (X *ᵥ v)).re
  rw [move_factor, Matrix.conjTranspose_conjTranspose, Matrix.star_dotProduct]
  rfl

/-- Both marked orders give twice the real part of the two ordered
operator products, with no commutativity assumption on the factors. -/
theorem adjacent_real (hA : ∀ e, (A e).IsHermitian) (hB : ∀ e, (B e).IsHermitian)
    (a : Fin n) (hn : 3 ≤ n) (v : M → ℂ) :
    let w := run (a+1+1) (n-2)
    (∑ u ∈ orders w, (term A B a (a+1) u v v + term A B (a+1) a u v v)).re =
      2 * (star v ⬝ᵥ (((w.map A).prod + (w.map B).prod) *ᵥ v)).re := by
  intro w
  rw [pair_sum]
  have he := adjacent_coefficient A B a hn
  change (∑ u ∈ orders w, _) = (w.reverse.map A).prod + (w.reverse.map B).prod +
    ((w.map A).prod + (w.map B).prod) at he
  rw [he, reverse_prod A hA, reverse_prod B hB, ← Matrix.conjTranspose_add, map_add,
    Complex.add_re, quad_adj, ← two_mul]
  rfl

omit [DecidableEq M] in
private theorem product_pair (X Y : Matrix M M ℂ) (hx : X.IsHermitian) (v : M → ℂ) :
    quad v (X * Y) = star (X *ᵥ v) ⬝ᵥ (Y *ᵥ v) := by
  change star v ⬝ᵥ ((X * Y) *ᵥ v) = _
  rw [← Matrix.mulVec_mulVec, move_factor, hx.eq]

/-- The four-cycle coefficient equals eight times the symmetrized
cross form, before division by the output dimension. -/
theorem opposite_real (A B : Fin 4 → Matrix M M ℂ) (hA : ∀ e, (A e).IsHermitian)
    (hB : ∀ e, (B e).IsHermitian) (v : M → ℂ) :
    (∑ u ∈ orders ([1,3] : List (Fin 4)), (term A B 0 2 u v v + term A B 2 0 u v v)).re =
      8 * (((star (A 1 *ᵥ v) ⬝ᵥ (B 3 *ᵥ v)) + (star (A 3 *ᵥ v) ⬝ᵥ (B 1 *ᵥ v))).re / 2) := by
  have h (i j : Fin 4) : (quad v (B j * A i)).re = (quad v (A i * B j)).re := by
    simpa only [Matrix.conjTranspose_mul, (hA i).eq, (hB j).eq] using quad_adj v (A i * B j)
  rw [pair_sum, opposite_coefficient, two_mul]
  simp only [map_add, Complex.add_re, h, product_pair _ _ (hA _) v]
  ring

end CapacityPositivity.Cycle
end
end

/- Positivity.CycleSelect -/
section
/-!
# Recovering the ordered products by subset evaluations

In the full permutation sum, suppose both endpoint vectors are supported
on two marks. Each surviving permutation then begins with one of the two
orders of these marks. Its remaining positions range bijectively over
the permutations of the unmarked edges.
-/

noncomputable section
namespace CapacityPositivity.Cycle
open scoped Matrix

variable {n : ℕ} {M : Type} [Fintype M] [DecidableEq M]

private def prefixed (a b : Fin n) (l : List (Fin n)) :=
  (orders l).image (fun u => a :: b :: u)

private theorem prefixed_sub {a b : Fin n} {l : List (Fin n)}
    (hp : (a :: b :: l).Perm (List.finRange n)) :
    prefixed a b l ⊆ orders (List.finRange n) := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  exact mem_orders.mpr ((((mem_orders.mp hu).cons b).cons a).trans hp)

private theorem disjoint_marks {a b : Fin n} {l : List (Fin n)}
    (hp : (a :: b :: l).Perm (List.finRange n)) :
    Disjoint (prefixed a b l) (prefixed b a l) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, he⟩ := Finset.mem_image.mp hy
  have hd := hp.nodup_iff.mpr (List.nodup_finRange n)
  exact (List.nodup_cons.mp hd).1 (List.mem_cons.mpr (Or.inl (List.cons.inj he).1.symm))

private theorem prefixed_mem {a b : Fin n} {l t : List (Fin n)}
    (hp : (a :: b :: l).Perm (List.finRange n)) (ht : (a :: b :: t).Perm (List.finRange n)) :
    a :: b :: t ∈ prefixed a b l :=
  Finset.mem_image.mpr ⟨t, mem_orders.mpr ((ht.trans hp.symm).cons_inv.cons_inv), rfl⟩

private theorem prefix_sum (a b : Fin n) (l : List (Fin n)) (f : List (Fin n) → ℝ) :
    (∑ u ∈ prefixed a b l, f u) = ∑ u ∈ orders l, f (a :: b :: u) :=
  Finset.sum_image (fun _ _ _ _ h => (List.cons.inj (List.cons.inj h).2).2)

/-- Restricting the two endpoint vectors to a pair of letters leaves the
two possible orders, each with all permutations of the remaining letters. -/
theorem restrict_orders (A : Fin n → Matrix M M ℂ) (v w : Fin n → M → ℂ)
    (a b : Fin n) (l : List (Fin n)) (hp : (a :: b :: l).Perm (List.finRange n))
    (hv : ∀ i, i ≠ a → i ≠ b → v i = 0) (hw : ∀ i, i ≠ a → i ≠ b → w i = 0) :
    (∑ u ∈ orders (List.finRange n), contribution A v w u) =
      ∑ u ∈ orders l, (contribution A v w (a :: b :: u) + contribution A v w (b :: a :: u)) := by
  have hp' : (b :: a :: l).Perm (List.finRange n) := (List.Perm.swap _ _ _).trans hp
  have hsub := Finset.union_subset (prefixed_sub hp) (prefixed_sub hp')
  have hz (x : List (Fin n)) (hx : x ∈ orders (List.finRange n))
      (ho : x ∉ prefixed a b l ∪ prefixed b a l) : contribution A v w x = 0 := by
    match x with
    | [] | [_] => rfl
    | i :: j :: t =>
      have ht := mem_orders.mp hx
      have hd := ht.nodup_iff.mpr (List.nodup_finRange n)
      have ne : i ≠ j := fun h => (List.nodup_cons.mp hd).1 (List.mem_cons.mpr (Or.inl h))
      by_cases hi : i = a ∨ i = b
      · by_cases hj : j = a ∨ j = b
        · exfalso
          apply ho
          have h : i = a ∧ j = b ∨ i = b ∧ j = a := by grind
          rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · subst i j
            exact Finset.mem_union_left _ (prefixed_mem hp ht)
          · subst i j
            exact Finset.mem_union_right _ (prefixed_mem hp' ht)
        · have h := not_or.mp hj
          simp [contribution, hw j h.1 h.2]
      · have h := not_or.mp hi
        simp [contribution, hv i h.1 h.2]
  rw [← Finset.sum_subset hsub hz, Finset.sum_union (disjoint_marks hp), prefix_sum, prefix_sum,
    Finset.sum_add_distrib]

variable [NeZero n] (A B : Fin n → Matrix M M ℂ)

/-- Keep only the two marked edges in an endpoint vector. -/
def endpoints (a b : Fin n) (v : M → ℂ) (i : Fin n) : (Fin n × Fin n) × M → ℂ :=
  if i = a ∨ i = b then Bundle.tensor (adj i) v else 0

theorem select_marks (a b : Fin n) (l : List (Fin n))
    (hp : (a :: b :: l).Perm (List.finRange n)) (v u : M → ℂ) {k : ℕ} (hk : k+2 = n) :
    difference (powerValue (factor A B) (endpoints a b v) (endpoints a b u) k) =
      (∑ w ∈ orders l, (term A B a b w v u + term A B b a w v u)).re := by
  rw [power_orders _ _ _ hk, restrict_orders _ _ _ a b l hp
    (fun i hi hj => by simp [endpoints, hi, hj]) (fun i hi hj => by simp [endpoints, hi, hj])]
  simp only [Complex.re_sum, Complex.add_re, term, contribution, endpoints, true_or, or_true,
    if_true]

/-- The subset coefficient for two adjacent marked edges. The overall
Neumann sign and division by the output dimension are external. -/
theorem adjacent_difference (hA : ∀ e, (A e).IsHermitian) (hB : ∀ e, (B e).IsHermitian)
    (a : Fin n) (hn : 3 ≤ n) (v : M → ℂ) :
    let w := run (a+1+1) (n-2)
    difference (powerValue (factor A B) (endpoints a (a+1) v) (endpoints a (a+1) v) (n-2)) =
      2 * (star v ⬝ᵥ (((w.map A).prod + (w.map B).prod) *ᵥ v)).re := by
  intro w
  have hp : (a :: (a+1) :: w).Perm (List.finRange n) := by
    apply perm_finRange
    · simp only [w, List.length_cons, run_length]
      omega
    · have he := run_nodup a (show n-2+1+1 ≤ n by omega)
      rwa [run_succ, run_succ] at he
  exact (select_marks A B _ _ _ hp v v (by omega)).trans (adjacent_real A B hA hB a hn v)

theorem opposite_difference (A B : Fin 4 → Matrix M M ℂ) (hA : ∀ e, (A e).IsHermitian)
    (hB : ∀ e, (B e).IsHermitian) (v : M → ℂ) :
    difference (powerValue (factor A B) (endpoints 0 2 v) (endpoints 0 2 v) 2) =
      8 * (((star (A 1 *ᵥ v) ⬝ᵥ (B 3 *ᵥ v)) + (star (A 3 *ᵥ v) ⬝ᵥ (B 1 *ᵥ v))).re / 2) := by
  have hp : ([0,2,1,3] : List (Fin 4)).Perm (List.finRange 4) :=
    perm_finRange _ rfl (by decide)
  exact (select_marks A B 0 2 [1,3] hp v v rfl).trans (opposite_real A B hA hB v)

end CapacityPositivity.Cycle
end
end

/- Positivity.CycleBounds -/
section
/-!
# Uniform bounds for a single edge and a two-sided factor

The square of the adjacency matrix of a single edge is the projection
onto its endpoints. Tensor products preserve the contraction inequality.
The only dimension entering the endpoint norm is the rank two of that
projection.
-/

noncomputable section
namespace CapacityPositivity.Cycle
open FilterVector
open scoped Matrix Kronecker ComplexOrder MatrixOrder

variable {I J M : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype M] [DecidableEq M] {n : ℕ} [NeZero n]

def Contractive (X : Matrix I I ℂ) : Prop := (1 - Xᴴ * X).PosSemidef

theorem Contractive.one : Contractive (1 : Matrix I I ℂ) := by
  simpa [Contractive] using (Matrix.PosSemidef.zero : (0 : Matrix I I ℂ).PosSemidef)

theorem Contractive.bound {X : Matrix I I ℂ} (h : Contractive X) (v : I → ℂ) :
    length (X *ᵥ v) ≤ length v := by
  have hp := Matrix.PosSemidef.dotProduct_mulVec_nonneg h v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at hp
  apply (sq_le_sq₀ (length_nonneg _) (length_nonneg _)).mp
  rw [← pair_self, ← pair_self, pair, pair, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  exact (Complex.le_def.mp hp).1

theorem Contractive.of_effect {X : Matrix I I ℂ} (h : 0 ≤ X) (h' : X ≤ 1) :
    Contractive X := by
  have h₀ := Matrix.nonneg_iff_posSemidef.mp h
  have h₁ := Matrix.le_iff.mp h'
  have h₂ := ((h₀.conjTranspose_mul_mul_same (1-X)).add
    (h₁.conjTranspose_mul_mul_same X)).add h₁
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h₀.isHermitian.eq] at h₂
  rw [Contractive, h₀.isHermitian.eq]
  convert! h₂ using 1
  noncomm_ring

theorem Contractive.kronecker {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : Contractive X) (hY : Contractive Y) : Contractive (X ⊗ₖ Y) := by
  unfold Contractive at *
  have h := (hX.kronecker (Matrix.PosSemidef.one (n := J))).add
    ((Matrix.posSemidef_conjTranspose_mul_self X).kronecker hY)
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.one_kronecker_one]
  convert! h using 1
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.add_apply]
  ring

theorem next_ne (hn : 2 ≤ n) (a : Fin n) : a+1 ≠ a := by
  intro he
  have hz : (1 : Fin n) = 0 := add_left_cancel (he.trans (add_zero a).symm)
  have := congrArg Fin.val hz
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at this

theorem adj_traceless (hn : 2 ≤ n) (a : Fin n) : (adj a).trace = 0 := by
  have h := next_ne hn a
  rw [adj, Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ h.symm,
    Matrix.trace_single_eq_of_ne _ _ _ h, add_zero]

theorem adj_sq (hn : 2 ≤ n) (a : Fin n) :
    adj a * adj a = Matrix.single a a 1 + Matrix.single (a+1) (a+1) 1 := by
  have h := next_ne hn a
  rw [adj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ h, Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, add_zero, zero_add]

theorem adj_contract (hn : 2 ≤ n) (a : Fin n) : Contractive (adj a) := by
  rw [Contractive, adj_conjTranspose, adj_sq hn, ← Matrix.diagonal_single,
    ← Matrix.diagonal_single, Matrix.diagonal_add, ← Matrix.diagonal_one',
    Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  have h := next_ne hn a
  by_cases hi : i = a
  · subst i
    simp [h.symm]
  · by_cases hj : i = a+1 <;> simp [hi, hj, show n ≠ 1 by omega]

theorem adj_square_trace (hn : 2 ≤ n) (a : Fin n) :
    ((adj a)ᴴ * adj a).trace = 2 := by
  rw [adj_conjTranspose, adj_sq hn, Matrix.trace_add, Matrix.trace_single_eq_same,
    Matrix.trace_single_eq_same, one_add_one_eq_two]

omit [DecidableEq M] in
theorem tensor_length_sq (hn : 2 ≤ n) (a : Fin n) (v : M → ℂ) :
    length (Bundle.tensor (adj a) v)^2 = 2 * length v^2 := by
  rw [← pair_self, ← pair_self, pair, pair, Bundle.pure_dot, adj_square_trace hn,
    two_mul, Complex.add_re, two_mul]

omit [DecidableEq M] in
theorem tensor_bound (hn : 2 ≤ n) (a : Fin n) (v : M → ℂ) :
    length (Bundle.tensor (adj a) v) ≤ 2 * length v := by
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num) (length_nonneg _))).mp
  rw [tensor_length_sq hn, mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem factor_bound (A B : Fin n → Matrix M M ℂ) (hA : ∀ i, 0 ≤ A i)
    (hA' : ∀ i, A i ≤ 1) (hB : ∀ i, 0 ≤ B i) (hB' : ∀ i, B i ≤ 1)
    (hn : 2 ≤ n) (i : Fin n) (x : (Fin n × Fin n) × M → ℂ) :
    length (factor A B i *ᵥ x) ≤ 2 * length x := by
  have hl : Contractive (Bundle.left (adj i)) := (adj_contract hn i).kronecker Contractive.one
  have hr : Contractive (Bundle.right (adj i)) := by
    rw [Bundle.right, adj_transpose]
    exact Contractive.one.kronecker (adj_contract hn i)
  rw [factor, Matrix.add_mulVec, two_mul]
  exact (length_add _ _).trans (add_le_add
    ((hl.kronecker (.of_effect (hA i) (hA' i))).bound x)
    ((hr.kronecker (.of_effect (hB i) (hB' i))).bound x))

theorem perturbation_trace (hn : 2 ≤ n) (h : ℝ) (S : Finset (Fin n)) :
    (h • ∑ i ∈ S, adj i).trace = 0 := by
  simp [Matrix.trace_smul, Matrix.trace_sum, adj_traceless hn]

theorem perturbation_hermitian (h : ℝ) (S : Finset (Fin n)) :
    (h • ∑ i ∈ S, adj i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_trivial]
  simp only [adj_conjTranspose]

theorem sum_length (hn : 2 ≤ n) (S : Finset (Fin n)) (x : Fin n → ℂ) :
    length ((∑ i ∈ S, adj i) *ᵥ x) ≤ S.card * length x := by
  induction S using Finset.induction_on with
  | empty => simp [length]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Matrix.add_mulVec, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
    exact (length_add _ _).trans (add_le_add ((adj_contract hn a).bound x) ih)

theorem perturbation_bound (hn : 2 ≤ n) (h : ℝ) (S : Finset (Fin n))
    (hh : |h| * n ≤ 1/2) (x : Fin n → ℂ) :
    length ((h • ∑ i ∈ S, adj i) *ᵥ x) ≤ (1/2) * length x := by
  rw [Matrix.smul_mulVec, length_smul]
  have hc : (S.card : ℝ) ≤ n := by exact_mod_cast (show S.card ≤ n by
    simpa using Finset.card_le_univ S)
  refine (mul_le_mul_of_nonneg_left (sum_length hn S x) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hc (abs_nonneg h)).trans hh)
    (length_nonneg _)

/-- The lower bound on the quadratic form holds in the whole ambient
output space, including the two-vertex case. -/
theorem perturbation_pd (hn : 2 ≤ n) (h : ℝ) (S : Finset (Fin n))
    (hh : |h| * n ≤ 1/2) : (1 + h • ∑ i ∈ S, adj i).PosDef := by
  let D := h • ∑ i ∈ S, adj i
  have herm : (1 + D).IsHermitian := Matrix.isHermitian_one.add (perturbation_hermitian h S)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos herm fun x hx => ?_
  have hx' : 0 < length x := norm_pos_iff.mpr (fun he => hx (by
    change WithLp.toLp 2 x = (0 : EuclideanSpace ℂ (Fin n)) at he
    exact congrArg WithLp.ofLp he))
  have lower := (abs_le.mp ((pair_bound x (D *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (perturbation_bound hn h S hh x) hx'.le))).1
  apply Complex.lt_def.mpr
  constructor
  · rw [Complex.zero_re, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re]
    change 0 < pair x x + pair x (D *ᵥ x)
    rw [pair_self]
    linarith only [lower, sq_pos_of_pos hx']
  · rw [Complex.zero_im, eq_comm, ← Complex.conj_eq_iff_im]
    symm
    refine (Matrix.star_dotProduct x ((1+D) *ᵥ x)).trans ?_
    rw [Matrix.star_mulVec, herm.eq, ← Matrix.dotProduct_mulVec]
    rfl

end CapacityPositivity.Cycle
end
end

/- Positivity.CyclePair -/
section
/-!
# The two-edge endpoint case

For two labels the single-edge matrices coincide. Either marked order
therefore contributes twice the squared norm, and the same formula as
for longer cycles holds with an empty internal product.
-/

noncomputable section
namespace CapacityPositivity.Cycle
open scoped Matrix
variable {n : ℕ} [NeZero n] {M : Type} [Fintype M] [DecidableEq M]

theorem adjacent_difference_two (A B : Fin n → Matrix M M ℂ)
    (hA : ∀ e, (A e).IsHermitian) (hB : ∀ e, (B e).IsHermitian)
    (a : Fin n) (hn : 2 ≤ n) (v : M → ℂ) :
    let w := run (a+1+1) (n-2)
    difference (powerValue (factor A B) (endpoints a (a+1) v) (endpoints a (a+1) v) (n-2)) =
      2 * (star v ⬝ᵥ (((w.map A).prod + (w.map B).prod) *ᵥ v)).re := by
  rcases hn.eq_or_lt with h | h
  · subst n
    have hp : [a,a+1].Perm (List.finRange 2) :=
      perm_finRange _ rfl (by simp)
    have he : adj (a+1) = adj a := by
      have h2 : ∀ i : Fin 2, i+1+1 = i := by
        intro i
        rw [add_assoc, show (1 : Fin 2) + 1 = 0 by rfl, add_zero]
      rw [adj, adj, h2, add_comm]
    have h0 : orders ([] : List (Fin 2)) = {[]} := by ext; simp
    rw [select_marks A B a (a+1) [] hp v v (k := 0) rfl, h0, Finset.sum_singleton]
    simp only [show 2-2 = 0 by rfl, run_zero, term, he, List.map_nil, List.prod_nil,
      Matrix.add_mulVec, Matrix.one_mulVec, Bundle.pure_dot, adj_square_trace (le_refl 2),
      dotProduct_add, two_mul, Complex.add_re]
  · exact adjacent_difference A B hA hB a h v

end CapacityPositivity.Cycle
end
end

/- Positivity.CyclePreparePick -/
section
/-!
# Selecting letters for a cycle

Zero denotes the sum over the full alphabet. A positive label selects the
letter whose index plus one is that label. Out-of-range labels select zero.
-/

namespace CapacityPositivity.Cycle

variable {d : ℕ} {α : Type} [AddCommMonoid α]

def pick (X : Fin d → α) (r : ℕ) : α :=
  ∑ i : Fin d, if r = 0 ∨ r = i.val+1 then X i else 0

@[simp] theorem pick_zero (X : Fin d → α) : pick X 0 = ∑ i, X i := by simp [pick]

@[simp] theorem pick_letter (X : Fin d → α) (i : Fin d) : pick X (i.val+1) = X i := by
  simp [pick, ← Fin.ext_iff]

theorem pick_out (X : Fin d → α) (r : ℕ) (hr : d < r) : pick X r = 0 := by
  refine Finset.sum_eq_zero fun i _ => if_neg ?_
  omega

end CapacityPositivity.Cycle
end

/- Positivity.Words -/
section
/-!
# Rational words for a signed score

The two orientations of a word share their rational coefficient. A mixed
atom averages the two possible orders of the letters instead. Index zero
denotes the sum of a whole family, including the auxiliary letters.
-/

namespace CapacityPositivity.Words

open Noncomputability GameEncoding FilterVector
open scoped Matrix

abbrev Atom := List ℕ ⊕ (ℕ × ℕ)
abbrev Expr := List (Fraction × Atom)
abbrev Poly := List (Fraction × List ℕ)

def index (t : Table) (q a : ℕ) := q * t.answers + a + 1

theorem index_rec {α : Type} [Primcodable α] {t : α → Table} {q a : α → ℕ}
    (ht : Primrec t) (hq : Primrec q) (ha : Primrec a) :
    Primrec fun z => index (t z) (q z) (a z) := by
  open Primrec in
  exact succ.comp (nat_add.comp (nat_mul.comp hq (succ.comp (fst.comp (snd.comp ht)))) ha)

variable {M : Type*} [Fintype M] [DecidableEq M]
  (A B : ℕ → Matrix M M ℂ) (v : M → ℂ)

noncomputable def atom : Atom → ℝ
  | .inl w => pair v (((w.map A).prod + (w.map B).prod) *ᵥ v)
  | .inr (i,j) => (pair (A i *ᵥ v) (B j *ᵥ v) + pair (A j *ᵥ v) (B i *ᵥ v)) / 2

noncomputable def eval (e : Expr) : ℝ :=
  (e.map fun p => p.1.val * atom A B v p.2).sum

def scale {α : Type} (c : Fraction) (e : List (Fraction × α)) :=
  e.map fun p => (c.times p.1, p.2)

def total {α : Type} (n : ℕ) (f : ℕ → List α) := (List.range n).flatMap f

theorem eval_append (e f : Expr) : eval A B v (e ++ f) = eval A B v e + eval A B v f := by
  simp [eval]

theorem eval_scale (c : Fraction) (e : Expr) :
    eval A B v (scale c e) = c.val * eval A B v e := by
  induction e with
  | nil => simp [eval, scale]
  | cons p e ih =>
    unfold eval scale at *
    simp only [List.map_cons, List.sum_cons, ih, RationalMatrix.val_times, mul_add, mul_assoc]

theorem eval_total (n : ℕ) (f : ℕ → Expr) :
    eval A B v (total n f) = ∑ i ∈ Finset.range n, eval A B v (f i) := by
  induction n with
  | zero => simp [total, eval]
  | succ n ih =>
    unfold total at *
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, eval_append, ih,
      Finset.sum_range_succ]

theorem eval_fin (n : ℕ) (f : ℕ → Expr) :
    eval A B v (total n f) = ∑ i : Fin n, eval A B v (f i.val) := by
  rw [eval_total, Finset.sum_range]

section Effective
open Primrec

theorem scale_rec {α : Type} [Primcodable α] : Primrec₂ (scale (α := α)) :=
  (list_map (g := fun (z : Fraction × List (Fraction × α)) (p : Fraction × α) =>
    (z.1.times p.1, p.2)) snd
    ((Fraction.times_rec.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂).to₂

theorem total_rec {α β : Type} [Primcodable α] [Primcodable β] {n : α → ℕ}
    {f : α → ℕ → List β} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun z => total (n z) (f z) :=
  list_flatMap (list_range.comp hn) hf

end Effective

end CapacityPositivity.Words
end


