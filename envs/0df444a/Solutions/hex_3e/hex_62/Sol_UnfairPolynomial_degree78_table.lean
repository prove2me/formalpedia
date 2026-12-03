-- Prove2me | solution 1 for UnfairPolynomial.degree78_table
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-03T02:42:28.994575+00:00
-- url     : https://prove2.me/submissions/1c9cd051-8ad3-4c6b-b117-a268d73776c9

import Mathlib.Data.Nat.Basic

import Mathlib.Data.List.Basic

import Mathlib.Data.Real.Basic

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.NormNum

import Lean.Elab.Tactic.Omega

import Mathlib.Algebra.Polynomial.Coeff

import Mathlib.Algebra.Polynomial.Degree.Operations

import Mathlib.Data.Nat.Bitwise

import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.Ring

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

noncomputable def enc (B : ℤ → ℝ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | r+1, n => tag (B n) + 3 * enc B r (n-1)

theorem enc_lt (B : ℤ → ℝ) (r : ℕ) (n : ℤ) :
    enc B r n < 3^r := by
  induction r generalizing n with
  | zero => simp [enc, Nat.mod_one]
  | succ r ih =>
    rw [enc, pow_succ]
    have h := ih (n-1)
    have ht := tag_bound (B n)
    omega

theorem enc_mod (B : ℤ → ℝ) (r : ℕ) (n : ℤ) :
    enc B (r+1) n % 3^r = enc B r n := by
  induction r generalizing n with
  | zero => simp [enc, Nat.mod_one]
  | succ r ih =>
    change (tag (B n) + 3 * enc B (r+1) (n-1)) % 3^(r+1) = tag (B n) + 3 * enc B r (n-1)
    rw [pow_succ, Nat.mul_comm (3^r) 3]
    have h := ih (n-1)
    have ht := tag_bound (B n)
    have hlt := enc_lt B r (n-1)
    have he : enc B (r+1) (n-1) =
        3^r*(enc B (r+1) (n-1)/3^r) + enc B r (n-1) := by
      rw [← h]
      exact (Nat.div_add_mod _ _).symm
    rw [he]
    have hh : tag (B n) + 3*(3^r*(enc B (r+1) (n-1)/3^r)+enc B r (n-1)) =
        (tag (B n)+3*enc B r (n-1)) + (3*3^r)*(enc B (r+1) (n-1)/3^r) := by ring
    rw [hh, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    omega


theorem enc_digit (B : ℤ → ℝ) (r i : ℕ) (n : ℤ)
    (hi : i < r) : enc B r n / 3^i % 3 = tag (B (n-i)) := by
  induction i generalizing r n with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [enc,pow_zero,Nat.div_one,Nat.cast_zero,sub_zero]
      have h := tag_bound (B n)
      omega
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [pow_succ, Nat.mul_comm (3^i) 3, ← Nat.div_div_eq_div_mul]
      have he : enc B (r+1) n / 3 = enc B r (n-1) := by
        rw [enc]
        have h := tag_bound (B n)
        omega
      rw [he, ih r (n-1) (by omega)]
      congr 2
      omega

theorem enc_next (B : ℤ → ℝ) (r : ℕ) (n : ℤ) (hr : 0 < r) :
    enc B r (n+1) = next r (enc B r n) (tag (B (n+1))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  unfold next
  rw [show k+1-1=k by omega, enc_mod]
  change tag (B (n+1)) + 3 * enc B k (n+1-1) = enc B k n * 3 + tag (B (n+1))
  rw [show n+1-1=n by omega]
  omega

theorem enc_zero (B : ℤ → ℝ) (r : ℕ) (n : ℤ)
    (h : ∀ i : ℕ, i < r → B (n-i)=0) : enc B r n=0 := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [enc]
    have h0 := h 0 (by omega)
    simp only [Nat.cast_zero,sub_zero] at h0
    rw [h0]
    have hz : enc B r (n-1)=0 := by
      apply ih
      intro i hi
      have hh := h (i+1) (by omega)
      convert hh using 2 <;> omega
    simp [tag,hz]

theorem enc_start (B : ℤ → ℝ) (r : ℕ) (hr : 0 < r)
    (h0 : B 0=1) (hneg : ∀ k < 0, B k=0) : enc B r 0=1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [enc,h0]
  have hz : enc B k (-1)=0 := by
    apply enc_zero
    intro i hi
    exact hneg _ (by omega)
  simp [tag,hz]


end UnfairPattern


namespace UnfairPattern
theorem excluded_real_cofactor_general (r p q a b : Nat) (L : List Nat)
    (hr : 0 < r) (hp : 1 ≤ p) (hpq : p < q) (hqr : q < r)
    (hc : cert r p q a b L = true)
    (α β : ℝ) (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (hb0 : 0 ≤ β) (hb1 : β ≤ 1)
    (ha : tag α = a) (hb : tag β = b)
    (B : ℤ → ℝ) (hB : ∀ k, 0 ≤ B k ∧ B k ≤ 1) (hB0 : B 0 = 1)
    (hneg : ∀ k < 0, B k = 0)
    (d : Nat) (hfin : ∀ k > (d:ℤ), B k = 0)
    (hprod : ∀ k : ℤ,
      B k + α*B (k-p) + β*B (k-q) + B (k-r) = 0 ∨
      B k + α*B (k-p) + β*B (k-q) + B (k-r) = 1) : False := by
  let S : Nat → Nat := fun n => enc B r n
  let T : Nat → Nat := fun n => tag (B ((n:ℤ)+1))
  have hstart : S 0 = 1 := by
    change enc B r 0 = 1
    exact enc_start B r hr hB0 hneg
  have hstep : ∀ n, S (n+1) = next r (S n) (T n) := by
    intro n
    simpa [S,T] using enc_next B r (n:ℤ) hr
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
    change legal r p q a b (enc B r n) (tag (B ((n:ℤ)+1))) = true
    change legal4 (tag (B ((n:ℤ)+1))) (mulTag a (digit (enc B r n) p))
      (mulTag b (digit (enc B r n) q)) (digit (enc B r n) r) = true
    have hd (i : Nat) (hi : 1 ≤ i) (hir : i ≤ r) :
        digit (enc B r n) i = tag (B ((n:ℤ)-((i-1:Nat):ℤ))) := enc_digit B r (i-1) n (by omega)
    rw [hd p hp (by omega), hd q (by omega) (by omega), hd r (by omega) le_rfl]
    simpa only [show (n:ℤ)-((p-1:Nat):ℤ)=(n:ℤ)+1-p by omega,
      show (n:ℤ)-((q-1:Nat):ℤ)=(n:ℤ)+1-q by omega,
      show (n:ℤ)-((r-1:Nat):ℤ)=(n:ℤ)+1-r by omega] using hh
  have hno := no_path r p q a b L hc S T hstart (fun _ => tag_bound _) hlegal hstep
  apply hno (d+r)
  change enc B r ((d+r:Nat):ℤ) = 0
  apply enc_zero
  intro i hi
  exact hfin _ (by omega)

end UnfairPattern


open Polynomial
namespace UnfairPattern

theorem general_exclusion (p q r : ℕ) (hr : 0 < r)
    (hp : 1 ≤ p) (hpq : p < q) (hqr : q < r)
    (a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (L : List Nat) (hL : cert r p q (tag a) (tag b) L = true) (B : Polynomial ℝ)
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
  exact excluded_real_cofactor_general r p q (tag a) (tag b) L hr hp hpq hqr hL
    a b ha.le ha1 hb.le hb1 rfl rfl U hU hUbase hUneg B.natDegree hUfin hUprod

end UnfairPattern
#print axioms UnfairPattern.general_exclusion

namespace UnfairPattern

def maskOf : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| maskOf xs

theorem maskOf_testBit (L : List Nat) (i : Nat) :
    (maskOf L).testBit i = L.contains i := by
  induction L with
  | nil => simp [maskOf]
  | cons x xs ih =>
    simp only [maskOf, Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Nat.testBit_two_pow, ih, List.contains_cons]
    by_cases h : x=i
    · subst x; simp
    · have h' : i ≠ x := Ne.symm h
      simp [h,h']

def certFast (r p q a b : Nat) (L : List Nat) (m : Nat) : Bool :=
  m.testBit 1 && !(m.testBit 0) &&
    L.all (fun s => [0,1,2].all (fun t =>
      !legal r p q a b s t || m.testBit (next r s t)))

theorem certFast_sound (r p q a b : Nat) (L : List Nat) (m : Nat)
    (hm : m = maskOf L) (hc : certFast r p q a b L m = true) :
    cert r p q a b L = true := by
  subst m
  simpa only [certFast, cert, maskOf_testBit] using hc

end UnfairPattern


set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace UnfairPattern
def r7_1_2_1_2 : List Nat := [1,3,11,35,105,107,317,321,323,953,965,969,971]
theorem r7_1_2_1_2_checked : cert 7 1 2 1 2 r7_1_2_1_2 = true := by decide
def r7_1_2_2_1 : List Nat := [1,5]
theorem r7_1_2_2_1_checked : cert 7 1 2 2 1 r7_1_2_2_1 = true := by decide
def r7_1_2_2_2 : List Nat := [1,5,15,17,47,51,53,143,155,159,161,429,431,467,479,483,485,1289,1293,1295,1401,1403,1439,1451,1455,1457]
theorem r7_1_2_2_2_checked : cert 7 1 2 2 2 r7_1_2_2_2 = true := by decide
def r7_1_3_1_2 : List Nat := [1,3,9,10,29,89,269,807,809]
theorem r7_1_3_1_2_checked : cert 7 1 3 1 2 r7_1_3_1_2 = true := by decide
def r7_1_3_2_1 : List Nat := [1,5,17]
theorem r7_1_3_2_1_checked : cert 7 1 3 2 1 r7_1_3_2_1 = true := by decide
def r7_1_4_1_2 : List Nat := [1,3,9,10,27,28,30,83,92,251,278,755,834,836,315,947]
theorem r7_1_4_1_2_checked : cert 7 1 4 1 2 r7_1_4_1_2 = true := by decide
def r7_1_4_2_1 : List Nat := [1,5,17,53]
theorem r7_1_4_2_1_checked : cert 7 1 4 2 1 r7_1_4_2_1 = true := by decide
def r7_1_4_2_2 : List Nat := [1,5,17,53,159,161,479,483,485,1437,1439,1451,1455,1457]
theorem r7_1_4_2_2_checked : cert 7 1 4 2 2 r7_1_4_2_2 = true := by decide
def r7_1_5_1_2 : List Nat := [1,3,9,10,27,28,30,81,82,84,90,91,245,254,272,737,764,818]
theorem r7_1_5_1_2_checked : cert 7 1 5 1 2 r7_1_5_1_2 = true := by decide
def r7_1_5_2_1 : List Nat := [1,5,17,53,161]
theorem r7_1_5_2_1_checked : cert 7 1 5 2 1 r7_1_5_2_1 = true := by decide
def r7_1_5_2_2 : List Nat := [1,5,17,53,161,483,485,1451,1455,1457]
theorem r7_1_5_2_2_checked : cert 7 1 5 2 2 r7_1_5_2_2 = true := by decide
def r7_2_3_1_2 : List Nat := [1,3,4,9,12,29,87,88,263,266,791]
theorem r7_2_3_1_2_checked : cert 7 2 3 1 2 r7_2_3_1_2 = true := by decide
def r7_2_3_2_1 : List Nat := [1,3,4,11,14,33,101,305,917]
theorem r7_2_3_2_1_checked : cert 7 2 3 2 1 r7_2_3_2_1 = true := by decide
def r7_2_3_2_2 : List Nat := [1,3,4,11,14,35,42,44,107,126,128,132,134,321,323,380,386,396,398,402,404,963,965,969,971,1140,1141,1160,1190,1196,1206,1208,1212,1214,1383]
theorem r7_2_3_2_2_checked : cert 7 2 3 2 2 r7_2_3_2_2 = true := by decide
def r7_2_4_2_1 : List Nat := [1,3,4,11,14,33,34,44]
theorem r7_2_4_2_1_checked : cert 7 2 4 2 1 r7_2_4_2_1 = true := by decide
def r8_1_2_1_2 : List Nat := [1,3,11,35,105,107,317,321,323,953,965,969,971,2859,2861,2897,2909,2913,2915]
theorem r8_1_2_1_2_checked : cert 8 1 2 1 2 r8_1_2_1_2 = true := by decide
def r8_1_2_2_1 : List Nat := [1,5]
theorem r8_1_2_2_1_checked : cert 8 1 2 2 1 r8_1_2_2_1 = true := by decide
def r8_1_2_2_2 : List Nat := [1,5,15,17,47,51,53,143,155,159,161,429,431,467,479,483,485,1289,1293,1295,1401,1403,1439,1451,1455,1457,3869,3881,3885,3887,4205,4209,4211,4317,4319,4355,4367,4371,4373]
theorem r8_1_2_2_2_checked : cert 8 1 2 2 2 r8_1_2_2_2 = true := by decide
def r8_1_3_1_2 : List Nat := [1,3,9,10,29,89,269,807,809,2423,2427,2429]
theorem r8_1_3_1_2_checked : cert 8 1 3 1 2 r8_1_3_1_2 = true := by decide
def r8_1_3_2_1 : List Nat := [1,5,17]
theorem r8_1_3_2_1_checked : cert 8 1 3 2 1 r8_1_3_2_1 = true := by decide
def r8_1_4_1_2 : List Nat := [1,3,9,10,27,28,30,83,92,251,278,755,834,836,2267,2502,2503,2510]
theorem r8_1_4_1_2_checked : cert 8 1 4 1 2 r8_1_4_1_2 = true := by decide
def r8_1_4_2_1 : List Nat := [1,5,17,53]
theorem r8_1_4_2_1_checked : cert 8 1 4 2 1 r8_1_4_2_1 = true := by decide
def r8_1_5_1_2 : List Nat := [1,3,9,10,27,28,30,81,82,84,90,91,245,254,272,737,764,818,2213,2294,2454,2456,801,2403,2404]
theorem r8_1_5_1_2_checked : cert 8 1 5 1 2 r8_1_5_1_2 = true := by decide
def r8_1_5_2_1 : List Nat := [1,5,17,53,161]
theorem r8_1_5_2_1_checked : cert 8 1 5 2 1 r8_1_5_2_1 = true := by decide
def r8_1_5_2_2 : List Nat := [1,5,17,53,161,483,485,1451,1455,1457,4353,4355,4367,4371,4373]
theorem r8_1_5_2_2_checked : cert 8 1 5 2 2 r8_1_5_2_2 = true := by decide
def r8_1_6_1_2 : List Nat := [1,3,9,10,27,28,30,81,82,84,90,91,243,244,246,252,253,270,271,273,731,740,758,812,821,2195,2222,2276,2438,2465]
theorem r8_1_6_1_2_checked : cert 8 1 6 1 2 r8_1_6_1_2 = true := by decide
def r8_1_6_2_1 : List Nat := [1,5,17,53,161,485]
theorem r8_1_6_2_1_checked : cert 8 1 6 2 1 r8_1_6_2_1 = true := by decide
def r8_1_6_2_2 : List Nat := [1,5,17,53,161,485,1455,1457,4367,4371,4373]
theorem r8_1_6_2_2_checked : cert 8 1 6 2 2 r8_1_6_2_2 = true := by decide
def r8_2_3_1_2 : List Nat := [1,3,4,9,12,29,87,88,263,266,791,2375]
theorem r8_2_3_1_2_checked : cert 8 2 3 1 2 r8_2_3_1_2 = true := by decide
def r8_2_3_2_1 : List Nat := [1,3,4,11,14,33,101,305,917,2751,2753]
theorem r8_2_3_2_1_checked : cert 8 2 3 2 1 r8_2_3_2_1 = true := by decide
def r8_2_5_2_1 : List Nat := [1,3,4,11,14,33,34,44,101,104,134,303,911,2735]
theorem r8_2_5_2_1_checked : cert 8 2 5 2 1 r8_2_5_2_1 = true := by decide
def r8_2_5_2_2 : List Nat := [1,3,4,11,14,33,34,44,101,104,134,305,312,314,402,404,917,938,944,1206,1208,1212,1214,2751,2753,2816,2832,2834,3620,3626,3636,3638,3642,3644]
theorem r8_2_5_2_2_checked : cert 8 2 5 2 2 r8_2_5_2_2 = true := by decide
def r8_3_4_1_2 : List Nat := [1,3,4,9,10,12,13,27,30,36,39,83,92,249,250,276,747,748,750,751,830,2243,2246,2252,2255,2492]
theorem r8_3_4_1_2_checked : cert 8 3 4 1 2 r8_3_4_1_2 = true := by decide
def r8_3_4_2_2 : List Nat := [1,3,4,9,10,12,13,29,32,38,41,89,98,114,116,123,125,267,268,296,344,350,369,371,375,377,803,806,888,890,1034,1052,1107,1109,1113,1115,1125,1127,1131,1133,2409,2411,2418,2420,2664,2666,2670,2672,3104,3156,3158,3323,3329,3341,3347,3375,3377,3381,3383,3393,3395,3399,3401,3408,3426,3663]
theorem r8_3_4_2_2_checked : cert 8 3 4 2 2 r8_3_4_2_2 = true := by decide
end UnfairPattern


set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
namespace UnfairPattern
def r8_1_4_2_2 : List Nat := [1,5,17,53,159,161,479,483,485,1437,1439,1451,1455,1457,4313,4317,4319,4353,4355,4367,4371,4373,6390,6048,6050,5022,5024,5028,5030,1946,1950,1952,1964,1968,1970,5840,5850,5851,5858,5894,5904,5905,5912,4398,4400,4430,4431,4433,4452,4454,4560,4562,4590,4592,4593,4595,4614,4616,74,78,80,168,170,171,173,177,179,234,236,240,242,560,564,566,648,650,654,656,657,659,663,665,720,722,726,728,222,224,504,505,512,513,514,521,531,532,539,704,708,710,1680,1682,1694,1698,1700,1944,1945,1962,1963,1971,1972,1979,1989,1990,1997,2162,2166,2168,2180,2184,2186,668,672,674,1512,1513,1517,1538,1541,1542,1544,1563,1565,1595,1596,1598,1617,1619,2112,2114,2126,2130,2132,5042,5046,5048,5082,5084,5096,5100,5102,5832,5833,5837,5886,5887,5891,5915,5916,5918,5937,5939,5969,5970,5972,5991,5993,6486,6488,6500,6504,6506,6540,6542,6554,6558,6560,2006,2016,2017,2024,4538,4539,4541,4551,4553,4625,4626,4627,4634,4689,4690,4697,4785,4787,4790,4794,4796,4853,4857,4859,6336,6337,6344,6380,6391,6398,2004,2018,2022,2124,2178,4376,4377,4379,4389,4391,4536,4623,4628,4632,4691,4695,4788,4851,6338,6342,6378,6392,6396,6498,6552,6018,6020,6051,6053,6072,6074,492,494,497,501,503,533,537,753,755,758,759,761,780,782,945,947,948,950,969,971,1235,1239,1241,1248,1250,1262,1266,1268,1449,5888,5889,5910,6014,6054,6056,6068,6372,6373,6536,6,8,11,15,47,51,488,749,762,764,776,951,953,963,965,1244,1431,1433,5892,5906,6012,6066,6374,6534,4934,4938,4940,5031,5033,5037,5039,5094,1476,1477,1484,1493,1503,1504,1511,1599,1601,1613,2259,2260,2267,2274,2276,2279,2283,2285,2342,2346,2348,2837,2841,2843,2846,2850,2852,2909,2913,2915,3707,3717,3718,3725,3746,3750,3752,3786,3788,3800,3804,3806,4349,4542,4544,4545,4547,4608,4610,4920,4922,5040,5994,5996,5997,5999,18,19,26,35,45,46,141,143,155,1466,2249,2288,2292,2294,2328,2330,2855,2859,2861,2891,2895,2897,3732,3734,4295,4299,4301,4554,4556,4596,4598,4916,5076,5078,6000,6002,6480,6482,1692,1973,1977,1991,1995,2160,4428,4429,4479,4481,4511,4512,4514,4533,4535,4799,4803,4805,4839,4841,261,288,506,510,515,519,702,1638,1640,1644,1646,2000,4862,4866,4868,4871,4875,4877,54,55,59,105,107,137,138,140,425,429,431,465,467,315,4635,542,546,548,666,1626,1628,2106,2108,4880,4884,4886,6320,6324,6326,5919,5921,5933,5973,5975,5987,162,164,165,167,317,321,323,411,413,414,416,420,422,477,1275,1277,1289,1293,1295,1395,1397,1401,1403,783,784,866,1520,1530,1531,1545,1547,1559,4914,4915,4932,4933,1464,1478,1482,1491,1505,1509,316,1287,1288,785,1998,1999,4878,4879,6318,6319,1518,1532,1536,5838,5852,5856,4637,4641,4643,4677,4679,4797,486,487,495,496,1233,1234,1242,1243,1260,1261,3827,3831,3833,3867,3869,3881,3885,3887,4185,4186,4193,4203,4204,4211,2351,2352,2354,2598,2600,4636,1620,1622,1623,1625,1674,1676,1677,1679,4392,4393,4436,4446,4447,4475,4515,4517,4529,3863,3864,3866,2355,2357,1514,1515,5834,5835,4394,4434,4448,789,791,803,807,809,909,911,915,917,1271,1458,1459,1463,1485,1486,1490,3699,3700,3704,3728,3729,3731,3782,3783,3785,786,788,4860,4861,4869,4870,56,57,186,188,216,218,219,221,303,305,423,4380,4382,4385,60,62,180,182,2369,2373,2375,2409,2411,2423,2427,2429,2727,2728,2735,2745,2746,2753,3813,3815,4374,4375,4457,4458,4460,4470,4472,2360,2364,2366,1460,1461,1487,1488,558,559,1269,1270,20,24,33,540,541,2,3,249,251,254,258,260,290,294,296,4383,4384,4461,4463,4466,3809,3810,3812,72,73,101,9,10,747,748,774,775,870,872,884,888,890,29,30,32,263,267,269,276,278,27,28,2241,2242,2246,2324,2325,2327,2612,2616,2618,2652,2654,2666,2670,2672,87,89,92,96,98,801,802,830,834,836,83,84,86,262,289,2405,2406,2408,2492,2502,2503,2510,252,253,867,869,756,757,2603,2607,2609,2270,2271,2273]
def r8_1_4_2_2_mask : Nat := 7251312272095869196458858051442098920739356097406594711763121485761257990996723840107245247263852027543195896593145749686040624788153579716546766646467337154215891409166078952348889333166639094339285263691495762166517687035277810430456375744750867435842012815970594935671039029905169372981662137544086770683335691009525243937247843202553272397589455702644249386197881438160546990577216691221657779285784037255014376695200461232265685045354759118345281835564695942654406136599239176541704088132328281199262707961002250702678237176149624957752094458648529972297012846603692156650609940771356484101836903546076761427878333791659314709526312283848469913291176208042254517897610941209366513378051504217976733893340030266163732551072704193193680347285469002645011017006138667002785260530720675001974113278092771781694089275333866921302025000295085358369097187521450169170418181582820532899996115638162950053429745226234696322264936114631749319557553143199585765744860007475381867140346512768800128615111244379741211533904003066736947955955504056001058826634898394774195167501094724667690375813729984940683294842695894941053807582826537197271174777265638724299820775715015338900908829029158825891442285628003996069460110636728963824282045743297807778286586675443512974002363358909930581196224329210667937967260931490819594241533095903135568048682243583314132776323288115348325282635162710771948726746441450911417116772551834479185020814476879198967603681505716131472723575057440222500225412154798505661045400818076135675485710813085974393162516294252570170210538300084601804555356616374074138398128496977415329253474648351260076325372347666606520202399349599859476262629707286970390374795803063915483412697583752973818961336100156056146727157492616400645146012115808341409609174820555334962328774469896295182208907716472540541746294508315767345605557995772458180984470755147325065409276335860982881702884312632739539879353607457815760250831261797026170261787809047435288141870567278
theorem r8_1_4_2_2_checked : cert 8 1 4 2 2 r8_1_4_2_2 = true := by
  apply certFast_sound 8 1 4 2 2 r8_1_4_2_2 r8_1_4_2_2_mask
  · decide
  · decide
def r8_2_5_1_2 : List Nat := [1,3,4,9,12,27,28,36,81,82,84,85,108,109,245,248,326,329,735,736,744,980,2207,2210,2234,2942,60,141,182,423,425,548,1271,1277,1646,3813,3814,3833,4938,4940,1692,1694,1698,1700,5078,5084,5094,5096,5100,5102,2112,2114,2130,2132,2160,2162,2166,2168,2178,2180,2184,2186,6336,6338,6342,6344,6390,6392,6396,6398,6482,6488,6498,6500,6504,6506,6536,6542,6552,6554,6558,6560,5888,5894,5904,5906,5910,5912,6050,6056,6066,6068,6072,6074,6324,6326,6372,6374,6378,6380,6486,6534,6540,4544,4560,4562,4592,4598,4608,4610,4614,4616,5028,5030,5046,5048,5076,5082,5850,5852,5856,5858,5996,6002,6012,6014,6018,6020,6480,510,512,558,560,564,566,654,656,672,674,702,704,708,710,720,722,726,728,1962,1964,1968,1970,2016,2018,2022,2024,2106,2108,2124,2126,4430,4436,4446,4448,4452,4454,4866,4868,4884,4886,4914,4916,4920,4922,4932,4934,6318,6320,1532,1538,1674,1675,1680,1681,5886,5887,5892,5893,6048,6049,6054,6055,170,186,188,218,224,234,236,240,242,1476,1478,1482,1484,1530,1536,1622,1628,1638,1640,1644,1676,1682,5834,5840,4596,4597,5024,5027,5040,5042,5043,5045,4538,4541,4554,4556,4557,4559,5022,5025,4428,4429,4434,4435,4590,4591,4382,4398,4400,666,668,669,671,1950,1952,1998,2000,2004,2006,492,494,540,542,546,1944,1946,164,167,180,183,185,648,650,651,653,24,26,72,74,78,80,5994,5995,6000,6001,1620,1621,1626,1627,5832,5833,5838,5839,216,217,222,223,4860,4862,4863,4865,4878,4880,4881,4883,4376,4379,4392,4394,4395,4397,1460,1466,1514,1520,8,56,62,4380,4381,4542,4543,168,169,18,20,21,23,504,506,507,509,54,55,61,63,69,1512,1513,1518,1519,1521,1527,162,163,165,166,189,190,209,4536,4537,4539,4540,4563,4564,4583,488,491,569,572,629,486,489,567,570,627,1464,1465,1473,1709,1887,1889,1458,1459,1467,1703,1881,1883,4421,5129,5661,5663,5667,5669,4374,4375,4377,4378,4401,4402,5109,5110,5645,5651,143,2265,2267,3863,3869,3879,3881,3885,3887,2,5,83,86,2205,2208,3815,3831,429,431,6,7,15,251,1287,1289,1293,1295,47,755,3861,3862,3867,3868,142,426,428]
def r8_2_5_1_2_mask : Nat := 7251312272095869196458858051442098920739356097406587078610513892881466586108892120576716489709892222331200456833838810356674418479611984633019879182593098835792451920656379293923216638694006884651024653741944566570196455943728778132260759506727627370005928100969220231078419748653350403406265026195193679163178029681355934766636485996764300434914549426159009555814698383553741610440877888086711797043151610662530652781572388825236677337191273406926621011380371758685135435396432816348584271176596593176734234703213306986408070753828569747803626761374576403956005053572418098576890721546317982442577491984500433732989684086910324037949027020215024822371474719391277626309840797562292617661468343300313716145059393999397421421694416944209815440027174483628229525328511532485672913155003626673083590208147053675150377149261254180387326879822573739011627577289218226793330878891616233953647299924960775356778753538914687169985152114433254530897895067562003432000878374138172965236341799044707555624754076709080634441329176358382163351026978708057149232815593521476387375375603670335699474664281783882146914474521864033905676714974251453735546984786866902368529965214741983192932345954527482054208368055069387300104560616695770094457731674624090197196804094453528203353163411431089515394877026378468599677994705892856769266987133030532018306425600498489710815342675996581276752486694933856648585178807861589208975351299707786967194430168991812561333220622601340301541249015082234714742431508545967648926498482316208819165503054455859403525054289656372230431233435208727150531895522004639679259824597424346327479066033388513806070974339065872298194635844654284142072953179608439296642435106577331995745891177764016481974707090507952578958344726724032483224119065544327343771092955172838458987332420753230991697744467318350908436451117263159806095018758686166301567974017544790194863909661368128179513508778699158191684351246032100435059058549393162988700318135084446326513525363710
theorem r8_2_5_1_2_checked : cert 8 2 5 1 2 r8_2_5_1_2 = true := by
  apply certFast_sound 8 2 5 1 2 r8_2_5_1_2 r8_2_5_1_2_mask
  · decide
  · decide
end UnfairPattern



namespace UnfairPattern
abbrev Shape := Nat × Nat × Nat × Nat × Nat

def HasCertificate (k : Shape) : Prop :=
  ∃ L, cert k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 L = true

theorem all_nil : ∀ k ∈ ([] : List Shape), HasCertificate k := by simp

theorem all_cons {x : Shape} {xs : List Shape}
    (hx : HasCertificate x) (hs : ∀ k ∈ xs, HasCertificate k) :
    ∀ k ∈ x::xs, HasCertificate k := by
  intro k hk
  rcases List.mem_cons.mp hk with h|h
  · simpa only [h] using hx
  · exact hs k h

theorem table78 : ∀ k ∈ ([(7,1,2,1,2),
      (7,1,2,2,1),
      (7,1,2,2,2),
      (7,1,3,1,2),
      (7,1,3,2,1),
      (7,1,4,1,2),
      (7,1,4,2,1),
      (7,1,4,2,2),
      (7,1,5,1,2),
      (7,1,5,2,1),
      (7,1,5,2,2),
      (7,2,3,1,2),
      (7,2,3,2,1),
      (7,2,3,2,2),
      (7,2,4,2,1),
      (8,1,2,1,2),
      (8,1,2,2,1),
      (8,1,2,2,2),
      (8,1,3,1,2),
      (8,1,3,2,1),
      (8,1,4,1,2),
      (8,1,4,2,1),
      (8,1,4,2,2),
      (8,1,5,1,2),
      (8,1,5,2,1),
      (8,1,5,2,2),
      (8,1,6,1,2),
      (8,1,6,2,1),
      (8,1,6,2,2),
      (8,2,3,1,2),
      (8,2,3,2,1),
      (8,2,5,1,2),
      (8,2,5,2,1),
      (8,2,5,2,2),
      (8,3,4,1,2),
      (8,3,4,2,2)] : List Shape), HasCertificate k :=
  all_cons ⟨r7_1_2_1_2, r7_1_2_1_2_checked⟩ (
    all_cons ⟨r7_1_2_2_1, r7_1_2_2_1_checked⟩ (
    all_cons ⟨r7_1_2_2_2, r7_1_2_2_2_checked⟩ (
    all_cons ⟨r7_1_3_1_2, r7_1_3_1_2_checked⟩ (
    all_cons ⟨r7_1_3_2_1, r7_1_3_2_1_checked⟩ (
    all_cons ⟨r7_1_4_1_2, r7_1_4_1_2_checked⟩ (
    all_cons ⟨r7_1_4_2_1, r7_1_4_2_1_checked⟩ (
    all_cons ⟨r7_1_4_2_2, r7_1_4_2_2_checked⟩ (
    all_cons ⟨r7_1_5_1_2, r7_1_5_1_2_checked⟩ (
    all_cons ⟨r7_1_5_2_1, r7_1_5_2_1_checked⟩ (
    all_cons ⟨r7_1_5_2_2, r7_1_5_2_2_checked⟩ (
    all_cons ⟨r7_2_3_1_2, r7_2_3_1_2_checked⟩ (
    all_cons ⟨r7_2_3_2_1, r7_2_3_2_1_checked⟩ (
    all_cons ⟨r7_2_3_2_2, r7_2_3_2_2_checked⟩ (
    all_cons ⟨r7_2_4_2_1, r7_2_4_2_1_checked⟩ (
    all_cons ⟨r8_1_2_1_2, r8_1_2_1_2_checked⟩ (
    all_cons ⟨r8_1_2_2_1, r8_1_2_2_1_checked⟩ (
    all_cons ⟨r8_1_2_2_2, r8_1_2_2_2_checked⟩ (
    all_cons ⟨r8_1_3_1_2, r8_1_3_1_2_checked⟩ (
    all_cons ⟨r8_1_3_2_1, r8_1_3_2_1_checked⟩ (
    all_cons ⟨r8_1_4_1_2, r8_1_4_1_2_checked⟩ (
    all_cons ⟨r8_1_4_2_1, r8_1_4_2_1_checked⟩ (
    all_cons ⟨r8_1_4_2_2, r8_1_4_2_2_checked⟩ (
    all_cons ⟨r8_1_5_1_2, r8_1_5_1_2_checked⟩ (
    all_cons ⟨r8_1_5_2_1, r8_1_5_2_1_checked⟩ (
    all_cons ⟨r8_1_5_2_2, r8_1_5_2_2_checked⟩ (
    all_cons ⟨r8_1_6_1_2, r8_1_6_1_2_checked⟩ (
    all_cons ⟨r8_1_6_2_1, r8_1_6_2_1_checked⟩ (
    all_cons ⟨r8_1_6_2_2, r8_1_6_2_2_checked⟩ (
    all_cons ⟨r8_2_3_1_2, r8_2_3_1_2_checked⟩ (
    all_cons ⟨r8_2_3_2_1, r8_2_3_2_1_checked⟩ (
    all_cons ⟨r8_2_5_1_2, r8_2_5_1_2_checked⟩ (
    all_cons ⟨r8_2_5_2_1, r8_2_5_2_1_checked⟩ (
    all_cons ⟨r8_2_5_2_2, r8_2_5_2_2_checked⟩ (
    all_cons ⟨r8_3_4_1_2, r8_3_4_1_2_checked⟩ (
    all_cons ⟨r8_3_4_2_2, r8_3_4_2_2_checked⟩ (
    all_nil))))))))))))))))))))))))))))))))))))

open Polynomial
end UnfairPattern
open UnfairPattern
theorem solution (p q r : ℕ) (hp : 1 ≤ p) (hpq : p < q) (hqr : q < r)
    (a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hgood : (r,p,q,if a=1 then 1 else 2,if b=1 then 1 else 2) ∈
      ([(7,1,2,1,2),
      (7,1,2,2,1),
      (7,1,2,2,2),
      (7,1,3,1,2),
      (7,1,3,2,1),
      (7,1,4,1,2),
      (7,1,4,2,1),
      (7,1,4,2,2),
      (7,1,5,1,2),
      (7,1,5,2,1),
      (7,1,5,2,2),
      (7,2,3,1,2),
      (7,2,3,2,1),
      (7,2,3,2,2),
      (7,2,4,2,1),
      (8,1,2,1,2),
      (8,1,2,2,1),
      (8,1,2,2,2),
      (8,1,3,1,2),
      (8,1,3,2,1),
      (8,1,4,1,2),
      (8,1,4,2,1),
      (8,1,4,2,2),
      (8,1,5,1,2),
      (8,1,5,2,1),
      (8,1,5,2,2),
      (8,1,6,1,2),
      (8,1,6,2,1),
      (8,1,6,2,2),
      (8,2,3,1,2),
      (8,2,3,2,1),
      (8,2,5,1,2),
      (8,2,5,2,1),
      (8,2,5,2,2),
      (8,3,4,1,2),
      (8,3,4,2,2)] : List (Nat × Nat × Nat × Nat × Nat)))
    (B : Polynomial ℝ) (hB0 : B.coeff 0 = 1) (hB : ∀ n, 0 ≤ B.coeff n)
    (hprod : ∀ n, ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n = 0 ∨
      ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n = 1) : False := by
  have ht (x : ℝ) (hx : 0 < x) : tag x = if x=1 then 1 else 2 := by
    simp [tag,hx.ne']
  have h := table78 _ hgood
  obtain ⟨L,hL⟩ := h
  change cert r p q (if a=1 then 1 else 2) (if b=1 then 1 else 2) L = true at hL
  rw [← ht a ha, ← ht b hb] at hL
  exact general_exclusion p q r (by omega) hp hpq hqr a b ha ha1 hb hb1 L hL B hB0 hB hprod



#print axioms solution