-- Prove2me | solution 1 for UnfairPolynomial.no_small_four_term
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-03T01:57:33.645556+00:00
-- url     : https://prove2.me/submissions/53fa4c5f-e9ec-4094-86bc-0f04bef91ea5

import Mathlib.Data.Nat.Basic

import Mathlib.Data.List.Basic


import Mathlib.Data.Real.Basic

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.NormNum

import Lean.Elab.Tactic.Omega

import Mathlib.Tactic.IntervalCases

import Mathlib.Algebra.Polynomial.Coeff

import Mathlib.Algebra.Polynomial.Degree.Operations

set_option maxHeartbeats 4000000

namespace UnfairPattern
def mulTag (a b : Nat) : Nat :=
  if a = 0 ∨ b = 0 then 0 else if a = 1 ∧ b = 1 then 1 else 2
def digit (s i : Nat) : Nat := s / 3^(i-1) % 3
def legal (r p q a b s t : Nat) : Bool :=
  let xs := [t, mulTag a (digit s p), mulTag b (digit s q), digit s r]
  let w := (xs.filter (· == 1)).length
  let f := (xs.filter (· == 2)).length
  (w == 0 && f == 0) || (w == 1 && f == 0) || (w == 0 && decide (2 ≤ f))
def next (r s t : Nat) : Nat := (s % 3^(r-1))*3+t
def cert (r p q a b : Nat) (L : List Nat) : Bool :=
  L.contains 1 && !(L.contains 0) &&
    L.all (fun s => [0,1,2].all (fun t =>
      !legal r p q a b s t || L.contains (next r s t)))

theorem no_path (r p q a b : Nat) (L : List Nat)
    (hc : cert r p q a b L = true)
    (S T : Nat → Nat) (hstart : S 0 = 1)
    (hT : ∀ n, T n ≤ 2)
    (hlegal : ∀ n, legal r p q a b (S n) (T n) = true)
    (hstep : ∀ n, S (n+1) = next r (S n) (T n)) :
    ∀ n, S n ≠ 0 := by
  simp only [cert, Bool.and_eq_true, Bool.not_eq_true'] at hc
  have hmem : ∀ n, L.contains (S n) = true := by
    intro n
    induction n with
    | zero => rw [hstart]; exact hc.1.1
    | succ n ih =>
      have hs : S n ∈ L := List.contains_iff_mem.mp ih
      have h := List.all_eq_true.mp hc.2 (S n) hs
      have ht : T n ∈ [0,1,2] := by
        have hb := hT n
        interval_cases T n <;> simp_all
      have hh := List.all_eq_true.mp h (T n) ht
      rw [hlegal n] at hh
      simp at hh
      rw [hstep]
      exact List.contains_iff_mem.mpr hh
  intro n h
  have hh := hmem n
  rw [h] at hh
  rw [hc.1.2] at hh
  contradiction

def r4_1_2_1_2 : List Nat := [1,3,11,35]
theorem r4_1_2_1_2_checked : cert 4 1 2 1 2 r4_1_2_1_2 = true := by decide
def r4_1_2_2_1 : List Nat := [1,5]
theorem r4_1_2_2_1_checked : cert 4 1 2 2 1 r4_1_2_2_1 = true := by decide
def r4_1_2_2_2 : List Nat := [1,5,15,17,47,51,53]
theorem r4_1_2_2_2_checked : cert 4 1 2 2 2 r4_1_2_2_2 = true := by decide
def r5_1_2_1_2 : List Nat := [1,3,11,35,105,107]
theorem r5_1_2_1_2_checked : cert 5 1 2 1 2 r5_1_2_1_2 = true := by decide
def r5_1_2_2_1 : List Nat := [1,5]
theorem r5_1_2_2_1_checked : cert 5 1 2 2 1 r5_1_2_2_1 = true := by decide
def r5_1_2_2_2 : List Nat := [1,5,15,17,47,51,53,143,155,159,161]
theorem r5_1_2_2_2_checked : cert 5 1 2 2 2 r5_1_2_2_2 = true := by decide
def r5_1_3_1_2 : List Nat := [1,3,9,10,29,89]
theorem r5_1_3_1_2_checked : cert 5 1 3 1 2 r5_1_3_1_2 = true := by decide
def r5_1_3_2_1 : List Nat := [1,5,17]
theorem r5_1_3_2_1_checked : cert 5 1 3 2 1 r5_1_3_2_1 = true := by decide
def r5_1_3_2_2 : List Nat := [1,5,17,51,53,155,159,161]
theorem r5_1_3_2_2_checked : cert 5 1 3 2 2 r5_1_3_2_2 = true := by decide
def r6_1_2_1_2 : List Nat := [1,3,11,35,105,107,317,321,323]
theorem r6_1_2_1_2_checked : cert 6 1 2 1 2 r6_1_2_1_2 = true := by decide
def r6_1_2_2_1 : List Nat := [1,5]
theorem r6_1_2_2_1_checked : cert 6 1 2 2 1 r6_1_2_2_1 = true := by decide
def r6_1_2_2_2 : List Nat := [1,5,15,17,47,51,53,143,155,159,161,429,431,467,479,483,485]
theorem r6_1_2_2_2_checked : cert 6 1 2 2 2 r6_1_2_2_2 = true := by decide
def r6_1_3_1_2 : List Nat := [1,3,9,10,29,89,269]
theorem r6_1_3_1_2_checked : cert 6 1 3 1 2 r6_1_3_1_2 = true := by decide
def r6_1_3_2_1 : List Nat := [1,5,17]
theorem r6_1_3_2_1_checked : cert 6 1 3 2 1 r6_1_3_2_1 = true := by decide
def r6_1_3_2_2 : List Nat := [1,5,17,51,53,155,159,161,465,467,479,483,485,666,540,542,164,168,170,494,504,505,512,24,26,54,56,57,59,78,80,74,162,163,171,172,179,236,240,242,222,224,486,487,491,515,516,518,537,539,708,710,722,726,728,667,674,2,3,15,87,89,92,96,98,153,668,672,720,543,545,564,566,8,9,10,47,261,262,269,276,278,290,294,296,461,546,548,558,560,702,704,173,177,234,29,30,32,141,143,99,182,186,188,216,218,650,654,656,519,521,533,90,91,423,424,431,299,648,649,492,506,510,101,105,107,272,273,275,488,489,20,60,62,72,303,305,317,321,323,6,11,180,181,18,19,33,35,100,300,302]
theorem r6_1_3_2_2_checked : cert 6 1 3 2 2 r6_1_3_2_2 = true := by decide
def r6_1_4_1_2 : List Nat := [1,3,9,10,27,28,30,83,92,251,278]
theorem r6_1_4_1_2_checked : cert 6 1 4 1 2 r6_1_4_1_2 = true := by decide
def r6_1_4_2_1 : List Nat := [1,5,17,53]
theorem r6_1_4_2_1_checked : cert 6 1 4 2 1 r6_1_4_2_1 = true := by decide
def r6_1_4_2_2 : List Nat := [1,5,17,53,159,161,479,483,485]
theorem r6_1_4_2_2_checked : cert 6 1 4 2 2 r6_1_4_2_2 = true := by decide
def r6_2_3_1_2 : List Nat := [1,3,4,9,12,29,87,88,263,266]
theorem r6_2_3_1_2_checked : cert 6 2 3 1 2 r6_2_3_1_2 = true := by decide
def r6_2_3_2_1 : List Nat := [1,3,4,11,14,33,101,305]
theorem r6_2_3_2_1_checked : cert 6 2 3 2 1 r6_2_3_2_1 = true := by decide
def r6_2_3_2_2 : List Nat := [1,3,4,11,14,35,42,44,107,126,128,132,134,321,323,380,386,396,398,402,404,411]
theorem r6_2_3_2_2_checked : cert 6 2 3 2 2 r6_2_3_2_2 = true := by decide

end UnfairPattern



set_option maxHeartbeats 3000000
namespace UnfairPattern

noncomputable def tag (x : ℝ) : Nat :=
  if x = 0 then 0 else if x = 1 then 1 else 2

theorem tag_bound (x : ℝ) : tag x ≤ 2 := by
  unfold tag
  split_ifs <;> decide

theorem tag_product (x y : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    tag (x*y) = mulTag (tag x) (tag y) := by
  by_cases hx0 : x = 0
  · simp [hx0,tag,mulTag]
  by_cases hy0 : y = 0
  · simp [hy0,tag,mulTag]
  have hp : 0 < x*y := mul_pos (lt_of_le_of_ne hx (Ne.symm hx0)) (lt_of_le_of_ne hy (Ne.symm hy0))
  by_cases hx' : x = 1
  · by_cases hy' : y = 1 <;> simp [hx',hy',hy0,tag,mulTag]
  · have hlt : x*y < 1 := calc
      _ ≤ x*1 := mul_le_mul_of_nonneg_left hy1 hx
      _ < 1 := by simpa using lt_of_le_of_ne hx1 hx'
    by_cases hy' : y = 1 <;> simp [tag,mulTag,hx0,hy0,hx',hy',ne_of_gt hp,ne_of_lt hlt]

def legal4 (a b c d : Nat) : Bool :=
  let xs := [a,b,c,d]
  let w := (xs.filter (· == 1)).length
  let f := (xs.filter (· == 2)).length
  (w == 0 && f == 0) || (w == 1 && f == 0) || (w == 0 && decide (2 ≤ f))

theorem legal_of_binary_sum (x y z w : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hs : x+y+z+w = 0 ∨ x+y+z+w = 1) :
    legal4 (tag x) (tag y) (tag z) (tag w) = true := by
  have hx0 : x ≠ 0 → 0 < x := fun h => lt_of_le_of_ne hx (Ne.symm h)
  have hxl : x ≠ 1 → x < 1 := lt_of_le_of_ne hx1
  have hy0 : y ≠ 0 → 0 < y := fun h => lt_of_le_of_ne hy (Ne.symm h)
  have hyl : y ≠ 1 → y < 1 := lt_of_le_of_ne hy1
  have hz0 : z ≠ 0 → 0 < z := fun h => lt_of_le_of_ne hz (Ne.symm h)
  have hzl : z ≠ 1 → z < 1 := lt_of_le_of_ne hz1
  have hw0 : w ≠ 0 → 0 < w := fun h => lt_of_le_of_ne hw (Ne.symm h)
  have hwl : w ≠ 1 → w < 1 := lt_of_le_of_ne hw1
  unfold tag
  rcases hs with hs|hs <;> split_ifs <;> first | decide | (simp_all [legal4] <;> linarith)

end UnfairPattern



namespace UnfairPattern

noncomputable def state (r : Nat) (B : ℤ → ℝ) (n : ℤ) : Nat :=
  (tag (B n) + 3*tag (B (n-1)) + 9*tag (B (n-2)) +
    27*tag (B (n-3)) + 81*tag (B (n-4)) + 243*tag (B (n-5))) % 3^r

theorem state_digit (r i : Nat) (B : ℤ → ℝ) (n : ℤ)
    (hr4 : 4 ≤ r) (hr6 : r ≤ 6) (hi : 1 ≤ i) (hir : i ≤ r) :
    digit (state r B n) i = tag (B (n-((i:ℤ)-1))) := by
  have h0 := tag_bound (B n)
  have h1 := tag_bound (B (n-1))
  have h2 := tag_bound (B (n-2))
  have h3 := tag_bound (B (n-3))
  have h4 := tag_bound (B (n-4))
  have h5 := tag_bound (B (n-5))
  interval_cases r <;> interval_cases i <;>
    norm_num [state,digit] <;> omega

theorem state_next (r : Nat) (B : ℤ → ℝ) (n : ℤ)
    (hr4 : 4 ≤ r) (hr6 : r ≤ 6) :
    state r B (n+1) = next r (state r B n) (tag (B (n+1))) := by
  have h0 := tag_bound (B n)
  have h1 := tag_bound (B (n-1))
  have h2 := tag_bound (B (n-2))
  have h3 := tag_bound (B (n-3))
  have h4 := tag_bound (B (n-4))
  have h5 := tag_bound (B (n-5))
  have hp := tag_bound (B (n+1))
  interval_cases r <;> norm_num [state,next] <;>
    simp only [show n+1-1=n by omega,show n+1-2=n-1 by omega,
      show n+1-3=n-2 by omega,show n+1-4=n-3 by omega,
      show n+1-5=n-4 by omega] <;> omega

theorem excluded_real_cofactor (r p q a b : Nat) (L : List Nat)
    (hr4 : 4 ≤ r) (hr6 : r ≤ 6) (hp : 1 ≤ p) (hpq : p < q) (hqr : q < r)
    (hc : cert r p q a b L = true)
    (α β : ℝ) (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (hb0 : 0 ≤ β) (hb1 : β ≤ 1)
    (ha : tag α = a) (hb : tag β = b)
    (B : ℤ → ℝ) (hB : ∀ k, 0 ≤ B k ∧ B k ≤ 1) (hB0 : B 0 = 1)
    (hneg : ∀ k < 0, B k = 0)
    (d : Nat) (hfin : ∀ k > (d:ℤ), B k = 0)
    (hprod : ∀ k : ℤ,
      B k + α*B (k-p) + β*B (k-q) + B (k-r) = 0 ∨
      B k + α*B (k-p) + β*B (k-q) + B (k-r) = 1) : False := by
  let S : Nat → Nat := fun n => state r B n
  let T : Nat → Nat := fun n => tag (B ((n:ℤ)+1))
  have hstart : S 0 = 1 := by
    change state r B 0 = 1
    interval_cases r <;> norm_num [state,hB0,tag,hneg]
  have hstep : ∀ n, S (n+1) = next r (S n) (T n) := by
    intro n
    simpa [S,T] using state_next r B (n:ℤ) hr4 hr6
  have hlegal : ∀ n, legal r p q a b (S n) (T n) = true := by
    intro n
    have hh := legal_of_binary_sum (B ((n:ℤ)+1)) (α*B ((n:ℤ)+1-p))
      (β*B ((n:ℤ)+1-q)) (B ((n:ℤ)+1-r))
      (hB _).1 (hB _).2 (mul_nonneg ha0 (hB _).1)
      (by nlinarith [mul_le_mul_of_nonneg_left (hB ((n:ℤ)+1-p)).2 ha0])
      (mul_nonneg hb0 (hB _).1)
      (by nlinarith [mul_le_mul_of_nonneg_left (hB ((n:ℤ)+1-q)).2 hb0])
      (hB _).1 (hB _).2 (hprod ((n:ℤ)+1))
    rw [tag_product _ _ ha0 ha1 (hB _).1 (hB _).2,
        tag_product _ _ hb0 hb1 (hB _).1 (hB _).2,ha,hb] at hh
    change legal r p q a b (state r B n) (tag (B ((n:ℤ)+1))) = true
    unfold legal
    rw [state_digit r p B n hr4 hr6 hp (by omega),
        state_digit r q B n hr4 hr6 (by omega) (by omega),
        state_digit r r B n hr4 hr6 (by omega) le_rfl]
    unfold legal4 at hh
    simpa only [show (n:ℤ)-(p-1)=(n:ℤ)+1-p by omega,
      show (n:ℤ)-(q-1)=(n:ℤ)+1-q by omega,
      show (n:ℤ)-(r-1)=(n:ℤ)+1-r by omega] using hh
  have hno := no_path r p q a b L hc S T hstart (fun _ => tag_bound _) hlegal hstep
  apply hno (d+6)
  change state r B ((d+6:Nat):ℤ) = 0
  unfold state
  rw [hfin _ (by omega), hfin _ (by omega), hfin _ (by omega),
    hfin _ (by omega), hfin _ (by omega), hfin _ (by omega)]
  simp [tag]

end UnfairPattern


namespace UnfairPattern

theorem small_cert_exists (r p q a b : ℕ) (hr4 : 4 ≤ r) (hr6 : r ≤ 6)
    (hp : 1 ≤ p) (hpq : p < q) (hs : p+q < r)
    (ha : a=1 ∨ a=2) (hb : b=1 ∨ b=2) (hn : ¬ (a=1 ∧ b=1)) :
    ∃ L, cert r p q a b L = true := by
  have hcases : (r=4 ∧ p=1 ∧ q=2) ∨
      (r=5 ∧ p=1 ∧ q=2) ∨
      (r=5 ∧ p=1 ∧ q=3) ∨
      (r=6 ∧ p=1 ∧ q=2) ∨
      (r=6 ∧ p=1 ∧ q=3) ∨
      (r=6 ∧ p=1 ∧ q=4) ∨
      (r=6 ∧ p=2 ∧ q=3) := by omega
  rcases hcases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (hn ⟨rfl,rfl⟩)
    · exact ⟨r4_1_2_1_2, r4_1_2_1_2_checked⟩
    · exact ⟨r4_1_2_2_1, r4_1_2_2_1_checked⟩
    · exact ⟨r4_1_2_2_2, r4_1_2_2_2_checked⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (hn ⟨rfl,rfl⟩)
    · exact ⟨r5_1_2_1_2, r5_1_2_1_2_checked⟩
    · exact ⟨r5_1_2_2_1, r5_1_2_2_1_checked⟩
    · exact ⟨r5_1_2_2_2, r5_1_2_2_2_checked⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (hn ⟨rfl,rfl⟩)
    · exact ⟨r5_1_3_1_2, r5_1_3_1_2_checked⟩
    · exact ⟨r5_1_3_2_1, r5_1_3_2_1_checked⟩
    · exact ⟨r5_1_3_2_2, r5_1_3_2_2_checked⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (hn ⟨rfl,rfl⟩)
    · exact ⟨r6_1_2_1_2, r6_1_2_1_2_checked⟩
    · exact ⟨r6_1_2_2_1, r6_1_2_2_1_checked⟩
    · exact ⟨r6_1_2_2_2, r6_1_2_2_2_checked⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (hn ⟨rfl,rfl⟩)
    · exact ⟨r6_1_3_1_2, r6_1_3_1_2_checked⟩
    · exact ⟨r6_1_3_2_1, r6_1_3_2_1_checked⟩
    · exact ⟨r6_1_3_2_2, r6_1_3_2_2_checked⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (hn ⟨rfl,rfl⟩)
    · exact ⟨r6_1_4_1_2, r6_1_4_1_2_checked⟩
    · exact ⟨r6_1_4_2_1, r6_1_4_2_1_checked⟩
    · exact ⟨r6_1_4_2_2, r6_1_4_2_2_checked⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (hn ⟨rfl,rfl⟩)
    · exact ⟨r6_2_3_1_2, r6_2_3_1_2_checked⟩
    · exact ⟨r6_2_3_2_1, r6_2_3_2_1_checked⟩
    · exact ⟨r6_2_3_2_2, r6_2_3_2_2_checked⟩
end UnfairPattern



open Polynomial
open UnfairPattern

theorem solution (p q r : ℕ) (hr4 : 4 ≤ r) (hr6 : r ≤ 6)
    (hp : 1 ≤ p) (hpq : p < q) (hs : p+q < r)
    (a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hf : a < 1 ∨ b < 1) (B : Polynomial ℝ)
    (hB0 : B.coeff 0 = 1) (hB : ∀ n, 0 ≤ B.coeff n)
    (hprod : ∀ n, ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n = 0 ∨
      ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n = 1) : False := by
  let U (k : ℤ) : ℝ := if 0 ≤ k then B.coeff k.toNat else 0
  have he (n : ℕ) :
      ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n =
        B.coeff n + a * (if p ≤ n then B.coeff (n-p) else 0) +
        b * (if q ≤ n then B.coeff (n-q) else 0) +
        (if r ≤ n then B.coeff (n-r) else 0) := by
    simp only [add_mul, one_mul, Polynomial.coeff_add, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  have hU0 (k : ℤ) : 0 ≤ U k := by
    unfold U
    split_ifs <;> simp [hB]
  have hcoeff (n : ℕ) : B.coeff n ≤ 1 := by
    have h := hprod n
    rw [he] at h
    have h1 : 0 ≤ (if p ≤ n then B.coeff (n-p) else 0) := by split_ifs <;> simp [hB]
    have h2 : 0 ≤ (if q ≤ n then B.coeff (n-q) else 0) := by split_ifs <;> simp [hB]
    have h3 : 0 ≤ (if r ≤ n then B.coeff (n-r) else 0) := by split_ifs <;> simp [hB]
    rcases h with h|h <;> linarith [mul_nonneg ha.le h1, mul_nonneg hb.le h2]
  have hU (k : ℤ) : 0 ≤ U k ∧ U k ≤ 1 := by
    refine ⟨hU0 k, ?_⟩
    unfold U
    split_ifs <;> simp [hcoeff]
  have hUbase : U 0 = 1 := by simp [U,hB0]
  have hUneg (k : ℤ) (hk : k < 0) : U k = 0 := by simp [U,not_le.mpr hk]
  have hUfin (k : ℤ) (hk : k > (B.natDegree : ℤ)) : U k = 0 := by
    have hn : 0 ≤ k := by omega
    have hd : B.natDegree < k.toNat := by omega
    simp [U,hn,Polynomial.coeff_eq_zero_of_natDegree_lt hd]
  have hshift (k : ℤ) (hk : 0 ≤ k) (j : ℕ) :
      U (k-j) = if j ≤ k.toNat then B.coeff (k.toNat-j) else 0 := by
    unfold U
    by_cases hj : j ≤ k.toNat
    · have hkj : 0 ≤ k-(j:ℤ) := by omega
      have hnat : (k-(j:ℤ)).toNat = k.toNat-j := by omega
      simp only [if_pos hj,if_pos hkj,hnat]
    · have hkj : ¬ 0 ≤ k-(j:ℤ) := by omega
      simp only [if_neg hj,if_neg hkj]
  have hUprod (k : ℤ) :
      U k + a*U (k-p) + b*U (k-q) + U (k-r) = 0 ∨
      U k + a*U (k-p) + b*U (k-q) + U (k-r) = 1 := by
    by_cases hk : 0 ≤ k
    · rw [hshift k hk p,hshift k hk q,hshift k hk r]
      have h := hprod k.toNat
      rw [he] at h
      simpa [U,hk] using h
    · have hkn : k < 0 := lt_of_not_ge hk
      rw [hUneg k hkn, hUneg (k-p) (by omega),hUneg (k-q) (by omega),
        hUneg (k-r) (by omega)]
      simp
  have ht (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
      tag x = 1 ∨ tag x = 2 := by
    by_cases h : x=1 <;> simp [tag,h,hx.ne']
  have hta := ht a ha ha1
  have htb := ht b hb hb1
  have hnot : ¬ (tag a=1 ∧ tag b=1) := by
    intro ⟨h1,h2⟩
    have hA : a=1 := by
      by_contra h
      simp [tag,ha.ne',h] at h1
    have hB' : b=1 := by
      by_contra h
      simp [tag,hb.ne',h] at h2
    rcases hf with h|h <;> linarith
  have hex := small_cert_exists r p q (tag a) (tag b) hr4 hr6 hp hpq hs hta htb hnot
  obtain ⟨L,hL⟩ := hex
  exact excluded_real_cofactor r p q (tag a) (tag b) L hr4 hr6 hp hpq (by omega)
    hL a b ha.le ha1 hb.le hb1 rfl rfl U hU hUbase hUneg B.natDegree hUfin hUprod




#print axioms solution