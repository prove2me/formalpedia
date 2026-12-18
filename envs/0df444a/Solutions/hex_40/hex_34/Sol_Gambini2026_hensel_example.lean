-- Prove2me | solution 1 for Gambini2026.hensel_example
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T08:17:14.861252+00:00
-- url     : https://prove2.me/submissions/bab3edf6-3dc4-46e0-b0e4-a4b869a8a5c3

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
/-!
# The 37-adic valuation of the unsigned Stirling number s(21386,21354)

Pack the first 33 coefficients of the rising product in base 2^1024.
The bound below prevents carries and a balanced tree lets the Lean kernel
compute the packed residue with just 15 levels of recursion.
-/

namespace PackedStirling

def B : ℕ := 2^1024

def block (m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i < 21386 then 1+B*i else 1
  | d+1, i => (block m d i * block m d (i+2^d)) % m

set_option maxHeartbeats 2000000 in
theorem computation : block (B^33) 15 0 / B^32 % 37^5 = 7496644 := by
  decide +kernel

open Finset

def c (n k : ℕ) : ℕ := if k ≤ n then Nat.stirlingFirst n (n-k) else 0

lemma cz (n : ℕ) : c n 0 = 1 := by simp [c, Nat.stirlingFirst_self]

lemma cs (n k : ℕ) : c (n+1) (k+1) = c n (k+1) + n * c n k := by
  by_cases h : k < n
  · have h1 : n-k = (n-(k+1))+1 := by omega
    unfold c
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      Nat.succ_sub_succ_eq_sub, h1, Nat.stirlingFirst_succ_succ, add_comm]
  by_cases e : k = n
  · subst k
    cases n with
    | zero => simp [c, Nat.stirlingFirst_succ_zero]
    | succ n => simp [c, Nat.stirlingFirst_succ_zero]
  · unfold c
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, add_zero]

lemma bound (n k : ℕ) : c n k ≤ (n+1)^(2*k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [cz]
    | succ k => simp [c]
  | succ n ih =>
    cases k with
    | zero => simp [cz]
    | succ k =>
      rw [cs, Nat.mul_succ, pow_add]
      calc
        _ ≤ (n+1)^(2*k+2) + n*(n+1)^(2*k) :=
          Nat.add_le_add (by rw [← Nat.mul_succ]; exact ih _) (Nat.mul_le_mul_left _ (ih _))
        _ = (n+1)^(2*k)*((n+1)^2+n) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (by rw [show (n+1+1)^2=(n+1)^2+n+(n+3) by ring]; omega)

def pack (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pack n k + B^k*c n k

lemma fits (n : ℕ) (hn : n ≤ 21386) (k : ℕ) (hk : k ≤ 33) : pack n k < B^k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have hc : c n k < B := lt_of_le_of_lt (bound n k)
      ((Nat.pow_le_pow_left (show n+1 ≤ 21387 by omega) _).trans_lt
        ((Nat.pow_le_pow_right (by decide : 0 < 21387) (show 2*k ≤ 64 by omega)).trans_lt
          (by decide +kernel : 21387^64 < B)))
    rw [pack, pow_succ]
    calc
      _ < B^k + B^k*c n k := Nat.add_lt_add_right (ih (by omega)) _
      _ = B^k*(c n k + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc

lemma step (n k : ℕ) : pack (n+1) (k+1) = pack n (k+1) + B*n*pack n k := by
  induction k with
  | zero => simp [pack, cz]
  | succ k ih =>
    rw [pack, ih, cs, pack.eq_2 n (k+1), pack.eq_2 n k, pow_succ]
    ring

def raw (n : ℕ) := ∏ i ∈ range n, (1+B*i)

lemma packed (n k : ℕ) : raw n ≡ pack n (k+1) [MOD B^(k+1)] := by
  induction n with
  | zero =>
    have h : ∀ j, pack 0 (j+1) = 1 := by
      intro j
      induction j with
      | zero => simp [pack, cz]
      | succ j ih => rw [pack, ih]; simp [c]
    simp [raw, h, Nat.ModEq]
  | succ n ih =>
    have hraw : raw (n+1) = raw n * (1+B*n) := prod_range_succ _ _
    rw [hraw, step]
    apply (ih.mul_right (1+B*n)).trans
    rw [pack.eq_2 n k]
    conv_lhs =>
      rw [show (pack n k + B^k*c n k)*(1+B*n) =
        pack n k + B^k*c n k + B*n*pack n k + B^(k+1)*(n*c n k) by ring]
    exact Nat.add_mul_mod_self_left _ _ _

def term (i : ℕ) := if i < 21386 then 1+B*i else 1

lemma tree (m d i : ℕ) :
    block m d i ≡ ∏ j ∈ range (2^d), term (i+j) [MOD m] := by
  induction d generalizing i with
  | zero => simp [block, term, Nat.ModEq]
  | succ d ih =>
    rw [block, pow_succ, mul_two, prod_range_add]
    simp only [← Nat.add_assoc]
    exact (Nat.mod_modEq _ _).trans ((ih i).mul (ih (i+2^d)))

lemma full_aux (m d n r : ℕ) (hn : n = 21386) (hd : 2^d = n+r) :
    block m d 0 ≡ raw n [MOD m] := by
  have h := tree m d 0
  simp only [Nat.zero_add] at h
  rw [hd, prod_range_add] at h
  have hx : (∏ i ∈ range r, term (n+i)) = 1 :=
    prod_eq_one fun i _ => if_neg (by omega)
  have he : (∏ i ∈ range n, term i) = raw n :=
    prod_congr rfl fun i hi => if_pos ((mem_range.mp hi).trans_eq hn)
  rw [hx, mul_one, he] at h
  exact h

lemma full (m : ℕ) : block m 15 0 ≡ raw 21386 [MOD m] :=
  full_aux m 15 21386 11382 rfl (by decide)

lemma reduced (m d i : ℕ) (hd : 0 < d) : block m d i % m = block m d i := by
  cases d with
  | zero => omega
  | succ d =>
    rw [block, Nat.mod_mod]

lemma extract (n : ℕ) (hn : n ≤ 21386) (k : ℕ) (hk : k < 33) :
    raw n % B^(k+1) / B^k = c n k := by
  have h : raw n % B^(k+1) = pack n (k+1) % B^(k+1) := packed n k
  rw [h, Nat.mod_eq_of_lt (fits n hn _ hk), pack,
    Nat.add_mul_div_left _ _ (pow_pos (by decide +kernel : B > 0) k),
    Nat.div_eq_of_lt (fits n hn k (by omega)), zero_add]

lemma residue : Nat.stirlingFirst 21386 21354 % 37^5 = 7496644 := by
  have h : block (B^33) 15 0 % B^33 = raw 21386 % B^33 := full _
  have hb : block (B^33) 15 0 % B^33 = block (B^33) 15 0 := reduced (B^33) 15 0 (by decide)
  have he := extract 21386 le_rfl 32 (by decide)
  rw [show (32:ℕ)+1=33 by decide] at he
  rw [← h, hb] at he
  have hc := computation
  rw [he, c, if_pos (by decide), show (21386:ℕ)-32=21354 by decide] at hc
  exact hc

lemma valuation (x : ℕ) (h : x % 37^5 = 7496644) : padicValNat 37 x = 4 := by
  let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have hn : x ≠ 0 := by intro e; rw [e, Nat.zero_mod] at h; contradiction
  have hm : x ≡ 7496644 [MOD 37^5] := h.trans (by decide)
  have h4 : 37^4 ∣ x := (hm.dvd_iff (by decide : 37^4 ∣ 37^5)).mpr (by decide)
  have h5 : ¬37^5 ∣ x := fun hd => (by decide : ¬37^5 ∣ 7496644) ((hm.dvd_iff dvd_rfl).mp hd)
  rw [padicValNat_dvd_iff_le hn] at h4 h5
  omega

end PackedStirling

theorem solution : padicValNat 37 (Nat.stirlingFirst 21386 21354) = 4 :=
  PackedStirling.valuation _ PackedStirling.residue

