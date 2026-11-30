-- Prove2me | solution 1 for IOM.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:54:37.334633+00:00
-- url     : https://prove2.me/submissions/fa478b38-f4f7-48fc-8252-2006c8d0a6a1

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

section

namespace IOM.Counts

open Polynomial IOM

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
theorem add_self' (p : (ZMod 2)[X]) : p + p = 0 := by rw [← two_mul, two_eq_zero', zero_mul]

theorem coeff_toPoly (a : Block) (j : ℕ) :
    (toPoly a).coeff j = if j < 128 ∧ a.getMsbD j then 1 else 0 := by
  unfold toPoly
  rw [Fin.sum_univ_eq_sum_range (fun i => if a.getMsbD i then (X : (ZMod 2)[X]) ^ i else 0) 128]
  simp only [finsetSum_coeff]
  have e : ∀ x, ((if a.getMsbD x = true then (X ^ x : (ZMod 2)[X]) else 0)).coeff j =
      if j = x then (if a.getMsbD j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> by_cases h2 : a.getMsbD x = true <;> simp [h, h2, coeff_X_pow]
  simp only [e, Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : j < 128 <;> by_cases h2 : a.getMsbD j = true <;> simp [h, h2]

theorem toPoly_xor (a b : Block) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext j; simp only [coeff_toPoly, coeff_add, BitVec.getMsbD_xor]
  by_cases h : j < 128
  · cases a.getMsbD j <;> cases b.getMsbD j <;> simp [h] <;> decide
  · simp [h]

theorem toPoly_zero : toPoly (0 : Block) = 0 := by ext j; simp [coeff_toPoly]

theorem degree_toPoly_lt (a : Block) : (toPoly a).degree < ((128 : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]; intro j hj
  rw [coeff_toPoly]; simp; omega

theorem toPoly_injective : Function.Injective toPoly := by
  intro a b h
  apply BitVec.eq_of_getMsbD_eq; intro i hi
  have := congrArg (fun f => f.coeff i) h
  simp only [coeff_toPoly] at this
  by_cases h1 : a.getMsbD i = true <;> by_cases h2 : b.getMsbD i = true <;> simp_all

theorem gcmPoly_monic : gcmPoly.Monic := by
  unfold gcmPoly; monicity!

theorem gcmPoly_natDegree : gcmPoly.natDegree = 128 := by
  unfold gcmPoly; compute_degree!

attribute [local irreducible] gcmPoly

theorem sumBits (c : ℕ → Bool) : ∀ n ≤ 128, ∃ a : ℕ,
    (∑ i ∈ Finset.range n, if c i then 2 ^ (127 - i) else 0) = 2 ^ (128 - n) * a ∧
    ∀ m, a.testBit m = (decide (m < n) && c (n - 1 - m)) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ha, hbit⟩ := ih (by omega)
    refine ⟨2 * a + (if c n then 1 else 0), ?_, ?_⟩
    · rw [Finset.sum_range_succ, ha]
      have : 128 - n = (128 - (n + 1)) + 1 := by omega
      have h2 : 127 - n = 128 - (n + 1) := by omega
      rw [this, h2, pow_succ]
      split <;> ring
    · intro m
      rcases m with _ | m
      · cases hc : c n <;> simp [hc, Nat.testBit_zero]
      · have : (2 * a + (if c n then 1 else 0)).testBit (m + 1) = a.testBit m := by
          cases hc : c n
          · simp [hc, Nat.testBit_succ]
          · have h1 : (2 * a + 1) / 2 = a := by omega
            simp [hc, Nat.testBit_succ, h1]
        rw [this, hbit]
        have : n + 1 - 1 - (m + 1) = n - 1 - m := by omega
        rw [this]; simp

theorem getMsbD_ofPoly (f : (ZMod 2)[X]) (j : ℕ) :
    (ofPoly f).getMsbD j = (decide (j < 128) && decide (f.coeff j = 1)) := by
  unfold ofPoly
  rw [Fin.sum_univ_eq_sum_range (fun i => if f.coeff i = 1 then 2 ^ (127 - i) else 0) 128]
  obtain ⟨a, ha, hbit⟩ := sumBits (fun i => decide (f.coeff i = 1)) 128 le_rfl
  simp only [decide_eq_true_eq] at ha
  rw [ha]
  simp only [BitVec.getMsbD, BitVec.getLsbD_ofNat]
  by_cases h : j < 128
  · simp only [h, decide_true, Bool.true_and]
    have : 128 - 128 = 0 := rfl
    rw [this, pow_zero, one_mul]
    have h2 : 128 - 1 - j < 128 := by omega
    have := hbit (127 - j)
    simp only [h2, decide_true, Bool.true_and] at this
    rw [show 128 - 1 - j = 127 - j from rfl] at *
    have h3 : 127 - j < 128 := by omega
    simpa [h3, show 128 - 1 - (127 - j) = j by omega] using this
  · simp [h]

theorem toPoly_ofPoly (f : (ZMod 2)[X]) (hf : f.degree < ((128 : ℕ) : WithBot ℕ)) :
    toPoly (ofPoly f) = f := by
  ext j
  rw [coeff_toPoly, getMsbD_ofPoly]
  by_cases h : j < 128
  · by_cases h2 : f.coeff j = 1
    · simp [h, h2]
    · have : f.coeff j = 0 := by
        have key : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
        exact key _ h2
      simp [h, h2, this]
  · have : f.coeff j = 0 := by
      apply coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le hf ?_
      exact_mod_cast (by omega : 128 ≤ j)
    simp [h, this]

abbrev Rg := (ZMod 2)[X] ⧸ Ideal.span {gcmPoly}

noncomputable def phi (a : Block) : Rg := Ideal.Quotient.mk _ (toPoly a)

theorem gcmPoly_degree : gcmPoly.degree = ((128 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree gcmPoly_monic.ne_zero, gcmPoly_natDegree]

theorem mk_gcmPoly : (Ideal.Quotient.mk (Ideal.span {gcmPoly}) gcmPoly) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _

theorem phi_xor (a b : Block) : phi (a ^^^ b) = phi a + phi b := by
  unfold phi; rw [toPoly_xor, map_add]

theorem degree_sub_lt_gen {f g : (ZMod 2)[X]} {k : ℕ} (h1 : f.degree < (k : WithBot ℕ))
    (h2 : g.degree < (k : WithBot ℕ)) : (f - g).degree < (k : WithBot ℕ) :=
  (degree_sub_le _ _).trans_lt (max_lt h1 h2)

theorem phi_injective : Function.Injective phi := by
  intro a b h
  apply toPoly_injective
  unfold phi at h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have hd : (toPoly a - toPoly b).degree < gcmPoly.degree := by
    rw [gcmPoly_degree]
    exact degree_sub_lt_gen (degree_toPoly_lt a) (degree_toPoly_lt b)
  generalize gcmPoly = p at h hd
  by_cases hz : toPoly a - toPoly b = 0
  · exact sub_eq_zero.mp hz
  · exact absurd (Polynomial.degree_le_of_dvd h hz) (not_le.2 hd)

theorem phi_gmul (a b : Block) : phi (gmul a b) = phi a * phi b := by
  have hlt : ((toPoly a * toPoly b) %ₘ gcmPoly).degree < ((128 : ℕ) : WithBot ℕ) := by
    rw [← gcmPoly_degree]; exact degree_modByMonic_lt _ gcmPoly_monic
  unfold phi gmul
  rw [toPoly_ofPoly _ hlt, ← map_mul]
  have := modByMonic_add_div (toPoly a * toPoly b) gcmPoly
  conv_rhs => rw [← this]
  rw [map_add, map_mul, mk_gcmPoly, zero_mul, add_zero]

theorem toPoly_shr (v : Block) :
    toPoly (v >>> 1) + (if v.getLsbD 0 then X ^ 128 else 0) = X * toPoly v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff 0 = 0 := by
      split <;> simp [coeff_X_pow]
    rw [coeff_add, e0]
    simp [coeff_toPoly, BitVec.getMsbD_ushiftRight]
  · rw [coeff_add, coeff_X_mul, coeff_toPoly, coeff_toPoly]
    simp only [BitVec.getMsbD_ushiftRight]
    by_cases h : j + 1 = 128
    · have hj : j = 127 := by omega
      subst hj
      have : v.getMsbD 127 = v.getLsbD 0 := by simp [BitVec.getMsbD_eq_getLsbD]
      rw [this]; cases hv : v.getLsbD 0 <;> simp [coeff_X_pow]
    · have e : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
        split <;> simp [coeff_X_pow, h]
      rw [e, add_zero]
      by_cases h2 : j + 1 < 128
      · have h3 : j < 128 := by omega
        simp [h2, h3]
      · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
        simp [this]

def redC : Block := 0xE1000000000000000000000000000000#128

theorem redC_bits : ∀ j : Fin 128, redC.getMsbD j = decide (j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 7) := by
  decide +kernel

theorem toPoly_redC : toPoly redC = 1 + X + X ^ 2 + X ^ 7 := by
  ext j
  rw [coeff_toPoly]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · have := redC_bits ⟨j, h⟩
    simp only at this
    rw [this]
    by_cases h0 : j = 0
    · subst h0; simp
    by_cases h1 : j = 1
    · subst h1; simp
    by_cases h2 : j = 2
    · subst h2; simp
    by_cases h7 : j = 7
    · subst h7; simp
    simp [h, h0, h1, h2, h7, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h7]
  · have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ 2 := by omega
    have h7 : j ≠ 7 := by omega
    simp [h, h0, h1, h2, h7, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h7]

def xt (v : Block) : Block := (v >>> 1) ^^^ (if v.getLsbD 0 then redC else 0)

noncomputable def xbar : Rg := Ideal.Quotient.mk _ X

theorem mk_X128 : Ideal.Quotient.mk (Ideal.span {gcmPoly}) (X ^ 128) =
    Ideal.Quotient.mk (Ideal.span {gcmPoly}) (1 + X + X ^ 2 + X ^ 7) := by
  have : (X ^ 128 : (ZMod 2)[X]) = gcmPoly + (1 + X + X ^ 2 + X ^ 7) := by
    unfold gcmPoly
    have := add_self' (1 + X + X ^ 2 + X ^ 7 : (ZMod 2)[X])
    linear_combination (-1 : (ZMod 2)[X]) * this
  rw [this, map_add, mk_gcmPoly, zero_add]

theorem phi_xt (v : Block) : phi (xt v) = xbar * phi v := by
  unfold phi xbar xt
  rw [← map_mul, ← toPoly_shr, toPoly_xor, map_add, map_add]
  by_cases hl : v.getLsbD 0 = true
  · simp only [hl, if_true, toPoly_redC, mk_X128]
  · have hl' : v.getLsbD 0 = false := by simpa using hl
    simp only [hl', Bool.false_eq_true, if_false, toPoly_zero]

def gmulStep (b : Block) (st : Block × Block) (i : ℕ) : Block × Block :=
  (xt st.1, if b.getMsbD i then st.2 ^^^ st.1 else st.2)

def gmulC (a b : Block) : Block := ((List.range 128).foldl (gmulStep b) (a, 0)).2

theorem phi_zero : phi 0 = 0 := by unfold phi; rw [toPoly_zero, map_zero]

theorem gmulC_aux (a b : Block) : ∀ k ≤ 128,
    phi ((List.range k).foldl (gmulStep b) (a, 0)).1 = xbar ^ k * phi a ∧
    phi ((List.range k).foldl (gmulStep b) (a, 0)).2 =
      (∑ i ∈ Finset.range k, if b.getMsbD i then xbar ^ i else 0) * phi a := by
  intro k
  induction k with
  | zero => intro _; simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, one_mul]; exact ⟨trivial, phi_zero⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [gmulStep]
    refine ⟨by rw [phi_xt, h1]; ring, ?_⟩
    rw [Finset.sum_range_succ]
    by_cases hb : b.getMsbD k = true
    · simp only [hb, if_true]
      rw [phi_xor, h2, h1]; ring
    · have hb' : b.getMsbD k = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, if_false]
      rw [h2]; ring

theorem phi_eq_sum (b : Block) : phi b = ∑ i ∈ Finset.range 128, if b.getMsbD i then xbar ^ i else 0 := by
  unfold phi toPoly xbar
  rw [Fin.sum_univ_eq_sum_range (fun i => if b.getMsbD i then (X : (ZMod 2)[X]) ^ i else 0) 128]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem phi_gmulC (a b : Block) : phi (gmulC a b) = phi a * phi b := by
  unfold gmulC
  rw [(gmulC_aux a b 128 le_rfl).2, ← phi_eq_sum]; ring

theorem gmul_eq_gmulC (a b : Block) : gmul a b = gmulC a b := by
  apply phi_injective; rw [phi_gmul, phi_gmulC]

theorem gcmPoly_separable : gcmPoly.Separable := by
  have hd : derivative gcmPoly = X ^ 6 + 1 := by
    unfold gcmPoly
    simp only [derivative_add, derivative_one, derivative_X, derivative_X_pow, map_natCast]
    have h1 : ((2 : ℕ) : (ZMod 2)[X]) = 0 := two_eq_zero'
    have h2 : ((7 : ℕ) : (ZMod 2)[X]) = 1 := by
      have : ((7 : ℕ) : (ZMod 2)[X]) = 3 * 2 + 1 := by push_cast; ring
      rw [this, two_eq_zero']; ring
    have h3 : ((128 : ℕ) : (ZMod 2)[X]) = 0 := by
      have : ((128 : ℕ) : (ZMod 2)[X]) = 64 * 2 := by push_cast; ring
      rw [this, two_eq_zero']; ring
    simp only [h1, h2, h3]
    norm_num
    ring
  unfold Polynomial.Separable
  rw [hd]
  set S : (ZMod 2)[X] := ∑ i ∈ Finset.range 21, (X ^ 6) ^ i with hS
  have geom : S * (X ^ 6 - 1) = (X ^ 6) ^ 21 - 1 := geom_sum_mul (X ^ 6) 21
  have key : (X ^ 6 + 1) * S = X ^ 126 + 1 := by
    have e : ((X : (ZMod 2)[X]) ^ 6) ^ 21 = X ^ 126 := by ring
    rw [e] at geom
    linear_combination geom + (S - 1) * two_eq_zero'
  refine ⟨1, X + X ^ 2 * S, ?_⟩
  unfold gcmPoly
  linear_combination (X ^ 2) * key + (X + X ^ 2 + X ^ 7 + X ^ 128) * two_eq_zero'

theorem rg_two : (2 : Rg) = 0 := by
  have := congrArg (Ideal.Quotient.mk (Ideal.span {gcmPoly})) two_eq_zero'
  rw [map_ofNat] at this
  exact this

theorem phi_eq_zero_iff (w : Block) : phi w = 0 ↔ w = 0 := by
  constructor
  · intro h
    unfold phi at h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have hd := degree_toPoly_lt w
    rw [← gcmPoly_degree] at hd
    by_cases hz : toPoly w = 0
    · exact toPoly_injective (hz.trans toPoly_zero.symm)
    · exact absurd (Polynomial.degree_le_of_dvd h hz) (not_le.2 hd)
  · intro h; subst h; exact phi_zero

theorem phi_sq_eq_zero {w : Block} (h : phi w * phi w = 0) : w = 0 := by
  rw [← phi_eq_zero_iff]
  unfold phi at h ⊢
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hsq := gcmPoly_separable.squarefree
  have : gcmPoly ∣ toPoly w ^ 2 := by rw [sq]; exact h
  exact (hsq.dvd_pow_iff_dvd (by norm_num)).1 this

theorem phi_sq_inj {a b : Block} (h : phi a * phi a = phi b * phi b) : a = b := by
  have h0 : phi (a ^^^ b) * phi (a ^^^ b) = 0 := by
    rw [phi_xor]
    have : (phi a + phi b) * (phi a + phi b) = phi a * phi a + phi b * phi b + 2 * (phi a * phi b) := by ring
    rw [this, rg_two, h]
    have : phi b * phi b + phi b * phi b = 2 * (phi b * phi b) := by ring
    rw [this, rg_two]; ring
  have := phi_sq_eq_zero h0
  simpa [BitVec.xor_eq_zero_iff] using this

end IOM.Counts

end

section

namespace IOM.Counts

open IOM

theorem foldl_int (l : List Bool) (a : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) a = a * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + b.toNat) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (2 * a + b.toNat), ih (2 * 0 + b.toNat), pow_succ]
    ring

theorem int_cons (b : Bool) (l : List Bool) : int (b :: l) = b.toNat * 2 ^ l.length + int l := by
  unfold int; simp only [List.foldl_cons]; rw [foldl_int]; ring

theorem int_nil : int [] = 0 := rfl

theorem int_lt (l : List Bool) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int_nil]
  | cons b l ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

theorem int_testBit (l : List Bool) (k : ℕ) :
    (int l).testBit k = (decide (k < l.length) && l.getD (l.length - 1 - k) false) := by
  induction l generalizing k with
  | nil => simp [int_nil]
  | cons b l ih =>
    rw [int_cons]
    have h1 := int_lt l
    have : b.toNat * 2 ^ l.length + int l = 2 ^ l.length * b.toNat + int l := by ring
    rw [this, Nat.testBit_two_pow_mul_add _ h1]
    by_cases hk : k < l.length
    · rw [if_pos hk, ih]
      have : (b :: l).length - 1 - k = (l.length - 1 - k) + 1 := by simp; omega
      rw [this]
      simp only [hk, List.length_cons, decide_true, Bool.true_and, List.getD_cons_succ]
      have : k < l.length + 1 := by omega
      simp [this]
    · rw [if_neg hk]
      by_cases hk2 : k = l.length
      · subst hk2
        cases b <;> simp
      · have h4 : ¬ k < (b :: l).length := by simp; omega
        have h3 : (b.toNat).testBit (k - l.length) = false := by
          have : k - l.length ≠ 0 := by omega
          obtain ⟨m', hm⟩ := Nat.exists_eq_succ_of_ne_zero this
          rw [hm]
          cases b <;> simp [Bool.toNat, Nat.testBit_succ]
        rw [h3, decide_eq_false h4]; rfl

theorem toBits_length (Z : Block) : (Block.toBits Z).length = 128 := by
  unfold Block.toBits; exact List.length_ofFn

theorem toBits_getD (Z : Block) (j : ℕ) :
    (Block.toBits Z).getD j false = (decide (j < 128) && Z.getMsbD j) := by
  unfold Block.toBits
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : j < 128
  · simp [h]
  · simp [h]

theorem str_length (ℓ a : ℕ) : (str ℓ a).length = ℓ := by
  unfold str; exact List.length_ofFn

theorem str_getD (ℓ a j : ℕ) :
    (str ℓ a).getD j false = (decide (j < ℓ) && a.testBit (ℓ - 1 - j)) := by
  unfold str
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : j < ℓ
  · simp [h]
  · simp [h]

theorem int_str (ℓ a : ℕ) (h : a < 2 ^ ℓ) : int (str ℓ a) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [int_testBit, str_length, str_getD]
  by_cases hk : k < ℓ
  · have : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    have h2 : ℓ - 1 - k < ℓ := by omega
    simp [hk, h2, this]
  · simp only [hk, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (i := k) (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem int_drop96 (Z : Block) : int ((Block.toBits Z).drop 96) = Z.toNat % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [int_testBit, Nat.testBit_mod_two_pow, List.length_drop, toBits_length]
  by_cases hk : k < 32
  · have h1 : 128 - 96 - 1 - k < 128 - 96 := by omega
    have h2 : ((Block.toBits Z).drop 96).getD (128 - 96 - 1 - k) false = Z.toNat.testBit k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, toBits_getD,
        BitVec.testBit_toNat, BitVec.getMsbD_eq_getLsbD]
      have : 96 + (128 - 96 - 1 - k) < 128 := by omega
      simp [this, show 128 - 1 - (96 + (128 - 96 - 1 - k)) = k by omega]
    rw [h2]
  · simp [hk]

theorem int_take96 (Z : Block) : int ((Block.toBits Z).take 96) = Z.toNat / 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [int_testBit, Nat.testBit_div_two_pow, List.length_take, toBits_length]
  by_cases hk : k < 96
  · have h1 : min 96 128 - 1 - k < 96 := by omega
    have h2 : ((Block.toBits Z).take 96).getD (min 96 128 - 1 - k) false = Z.toNat.testBit (k + 32) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h1, ← List.getD_eq_getElem?_getD, toBits_getD,
        BitVec.testBit_toNat, BitVec.getMsbD_eq_getLsbD]
      have : min 96 128 - 1 - k < 128 := by omega
      simp [this, show 95 - k < 128 by omega, show 127 - (95 - k) = k + 32 by omega]
    rw [h2]; simp [hk]
  · have : ¬ k < min 96 128 := by omega
    rw [decide_eq_false this, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (i := k + 32) (lt_of_lt_of_le (BitVec.isLt Z) (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem int_append (l1 l2 : List Bool) : int (l1 ++ l2) = int l1 * 2 ^ l2.length + int l2 := by
  induction l1 with
  | nil => simp [int_nil]
  | cons b l ih =>
    rw [List.cons_append, int_cons, int_cons, ih]
    simp only [List.length_append, pow_add]; ring

theorem inc_toNat (Z : Block) :
    (inc Z).toNat = Z.toNat / 2 ^ 32 * 2 ^ 32 + (Z.toNat % 2 ^ 32 + 1) % 2 ^ 32 := by
  unfold inc Block.ofBits msb lsb
  rw [toBits_length, show 128 - 32 = 96 from rfl, BitVec.toNat_ofNat]
  have hk : (int ((Block.toBits Z).drop 96) + 1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hlen : ((Block.toBits Z).take 96 ++ str 32 ((int ((Block.toBits Z).drop 96) + 1) % 2 ^ 32)).length = 128 := by
    simp [str_length, toBits_length]
  have key : int ((Block.toBits Z).take 96 ++
      str 32 ((int ((Block.toBits Z).drop 96) + 1) % 2 ^ 32)) =
      Z.toNat / 2 ^ 32 * 2 ^ 32 + (Z.toNat % 2 ^ 32 + 1) % 2 ^ 32 := by
    rw [int_append, int_take96, int_str _ _ hk, int_drop96, str_length]
  have hN := int_lt ((Block.toBits Z).take 96 ++ str 32 ((int ((Block.toBits Z).drop 96) + 1) % 2 ^ 32))
  rw [hlen, key] at hN
  rw [key]
  exact Nat.mod_eq_of_lt hN

theorem incIter_toNat (r : ℕ) (Z : Block) :
    (inc^[r] Z).toNat = Z.toNat / 2 ^ 32 * 2 ^ 32 + (Z.toNat % 2 ^ 32 + r) % 2 ^ 32 := by
  induction r with
  | zero => simp only [Function.iterate_zero, id_eq, add_zero]; omega
  | succ r ih =>
    rw [Function.iterate_succ_apply', inc_toNat, ih]
    have : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [this]
    omega

theorem xor_split (hi a b : ℕ) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (hi * 2 ^ 32 + a) ^^^ b = hi * 2 ^ 32 + (a ^^^ b) := by
  have hab : a ^^^ b < 2 ^ 32 := Nat.xor_lt_two_pow ha hb
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, show hi * 2 ^ 32 + a = 2 ^ 32 * hi + a by ring,
    show hi * 2 ^ 32 + (a ^^^ b) = 2 ^ 32 * hi + (a ^^^ b) by ring,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hab, Nat.testBit_xor]
  by_cases hj : j < 32
  · simp [hj]
  · have : b.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, this]

theorem incIter_xor (r : ℕ) (Z : Block) :
    inc^[r] Z = Z ^^^ BitVec.ofNat 128 ((Z.toNat % 2 ^ 32) ^^^ ((Z.toNat % 2 ^ 32 + r) % 2 ^ 32)) := by
  apply BitVec.eq_of_toNat_eq
  rw [incIter_toNat, BitVec.toNat_xor, BitVec.toNat_ofNat]
  have hY : Z.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hy : (Z.toNat % 2 ^ 32 + r) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hD : (Z.toNat % 2 ^ 32) ^^^ ((Z.toNat % 2 ^ 32 + r) % 2 ^ 32) < 2 ^ 128 :=
    lt_of_lt_of_le (Nat.xor_lt_two_pow hY hy) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [Nat.mod_eq_of_lt hD]
  have hZ : Z.toNat = Z.toNat / 2 ^ 32 * 2 ^ 32 + Z.toNat % 2 ^ 32 := by omega
  have := xor_split (Z.toNat / 2 ^ 32) (Z.toNat % 2 ^ 32) ((Z.toNat % 2 ^ 32) ^^^ ((Z.toNat % 2 ^ 32 + r) % 2 ^ 32))
    hY (Nat.xor_lt_two_pow hY hy)
  rw [← hZ] at this
  rw [this, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

end IOM.Counts

end

section

namespace IOM.Counts

theorem xor_two (a b c d : ℕ) (hb : b < 2) (hd : d < 2) :
    (2 * a + b) ^^^ (2 * c + d) = 2 * (a ^^^ c) + (b ^^^ d) := by
  have hbd : b ^^^ d < 2 := Nat.xor_lt_two_pow (n := 1) hb hd
  apply Nat.eq_of_testBit_eq
  intro j
  rcases j with _ | j
  · rw [Nat.testBit_xor]
    simp only [Nat.testBit_zero]
    interval_cases b <;> interval_cases d <;> simp <;> omega
  · rw [Nat.testBit_xor]
    simp only [Nat.testBit_succ]
    have e1 : (2 * a + b) / 2 = a := by omega
    have e2 : (2 * c + d) / 2 = c := by omega
    have e3 : (2 * (a ^^^ c) + (b ^^^ d)) / 2 = a ^^^ c := by omega
    rw [e1, e2, e3, Nat.testBit_xor]

theorem carry_one : ∀ n h : ℕ, 1 ≤ n → h < 2 ^ n →
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ h ^^^ ((h + 1) % 2 ^ n) = 2 ^ j - 1 := by
  intro n
  induction n with
  | zero => intro h hn; omega
  | succ n ih =>
    intro h _ hh
    rcases Nat.even_or_odd' h with ⟨a, ha | ha⟩
    · -- h = 2a, even
      refine ⟨1, le_refl _, by omega, ?_⟩
      have hlt : h + 1 < 2 ^ (n + 1) := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      rw [Nat.mod_eq_of_lt hlt, ha]
      have := xor_two a 0 a 1 (by norm_num) (by norm_num)
      simpa using this
    · -- h = 2a+1
      by_cases hmax : h + 1 = 2 ^ (n + 1)
      · refine ⟨n + 1, by omega, le_refl _, ?_⟩
        rw [hmax, Nat.mod_self]
        have : h = 2 ^ (n + 1) - 1 := by omega
        rw [Nat.xor_zero, this]
      · have hlt : h + 1 < 2 ^ (n + 1) := by omega
        rw [Nat.mod_eq_of_lt hlt]
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          have : h < 2 := by simpa using hh
          omega
        · have ha2 : a < 2 ^ n := by
            have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
            omega
          obtain ⟨j, hj1, hjn, hj⟩ := ih a hn ha2
          have hlt2 : a + 1 < 2 ^ n := by
            have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
            omega
          rw [Nat.mod_eq_of_lt hlt2] at hj
          refine ⟨j + 1, by omega, by omega, ?_⟩
          have h1 : h + 1 = 2 * (a + 1) + 0 := by omega
          rw [h1, ha, xor_two a 1 (a + 1) 0 (by norm_num) (by norm_num), hj]
          have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          rw [pow_succ]
          norm_num
          omega

theorem xor_four (a b c d : ℕ) (hb : b < 4) (hd : d < 4) :
    (4 * a + b) ^^^ (4 * c + d) = 4 * (a ^^^ c) + (b ^^^ d) := by
  have e1 : 4 * a + b = 2 * (2 * a + b / 2) + b % 2 := by omega
  have e2 : 4 * c + d = 2 * (2 * c + d / 2) + d % 2 := by omega
  rw [e1, e2, xor_two _ _ _ _ (by omega) (by omega), xor_two _ _ _ _ (by omega) (by omega)]
  have : (b / 2) ^^^ (d / 2) < 2 := Nat.xor_lt_two_pow (n := 1) (by omega) (by omega)
  have : (b % 2) ^^^ (d % 2) < 2 := Nat.xor_lt_two_pow (n := 1) (by omega) (by omega)
  have h3 : b ^^^ d = 2 * ((b / 2) ^^^ (d / 2)) + ((b % 2) ^^^ (d % 2)) := by
    have := xor_two (b / 2) (b % 2) (d / 2) (d % 2) (by omega) (by omega)
    rw [show 2 * (b / 2) + b % 2 = b by omega, show 2 * (d / 2) + d % 2 = d by omega] at this
    exact this
  rw [h3]; ring

theorem carry_r1 (Y : ℕ) (hY : Y < 2 ^ 32) :
    ∃ j, 1 ≤ j ∧ j ≤ 32 ∧ Y ^^^ ((Y + 1) % 2 ^ 32) = 2 ^ j - 1 :=
  carry_one 32 Y (by norm_num) hY

theorem carry_r2 (Y : ℕ) (hY : Y < 2 ^ 32) :
    ∃ j, 1 ≤ j ∧ j ≤ 31 ∧ Y ^^^ ((Y + 2) % 2 ^ 32) = 2 * (2 ^ j - 1) := by
  obtain ⟨h, l, hl, rfl⟩ : ∃ h l, l < 2 ∧ Y = 2 * h + l := ⟨Y / 2, Y % 2, by omega, by omega⟩
  obtain ⟨j, hj1, hj2, hj⟩ := carry_one 31 h (by norm_num) (by omega)
  refine ⟨j, hj1, hj2, ?_⟩
  have e2 : (2 * h + l + 2) % 2 ^ 32 = 2 * ((h + 1) % 2 ^ 31) + l := by omega
  rw [e2, xor_two _ _ _ _ hl hl, hj]
  simp

theorem carry_r4 (Y : ℕ) (hY : Y < 2 ^ 32) :
    ∃ j, 1 ≤ j ∧ j ≤ 30 ∧ Y ^^^ ((Y + 4) % 2 ^ 32) = 4 * (2 ^ j - 1) := by
  obtain ⟨h, l, hl, rfl⟩ : ∃ h l, l < 4 ∧ Y = 4 * h + l := ⟨Y / 4, Y % 4, by omega, by omega⟩
  obtain ⟨j, hj1, hj2, hj⟩ := carry_one 30 h (by norm_num) (by omega)
  refine ⟨j, hj1, hj2, ?_⟩
  have e2 : (4 * h + l + 4) % 2 ^ 32 = 4 * ((h + 1) % 2 ^ 30) + l := by omega
  rw [e2, xor_four _ _ _ _ hl hl, hj]
  simp

theorem carry_r3 (Y : ℕ) (hY : Y < 2 ^ 32) :
    (Y % 4 = 0 ∧ Y ^^^ ((Y + 3) % 2 ^ 32) = 3) ∨
    (∃ j, 1 ≤ j ∧ j ≤ 30 ∧ (Y ^^^ ((Y + 3) % 2 ^ 32) = 4 * (2 ^ j - 1) + 1 ∨
        Y ^^^ ((Y + 3) % 2 ^ 32) = 4 * (2 ^ j - 1) + 3)) := by
  obtain ⟨h, l, hl, rfl⟩ : ∃ h l, l < 4 ∧ Y = 4 * h + l := ⟨Y / 4, Y % 4, by omega, by omega⟩
  obtain ⟨j, hj1, hj2, hj⟩ := carry_one 30 h (by norm_num) (by omega)
  by_cases h0 : l = 0
  · left
    subst h0
    refine ⟨by omega, ?_⟩
    have e2 : (4 * h + 0 + 3) % 2 ^ 32 = 4 * h + 3 := by omega
    rw [e2, xor_four _ _ _ _ (by omega) (by omega), Nat.xor_self]
    simp
  · right
    refine ⟨j, hj1, hj2, ?_⟩
    have e2 : (4 * h + l + 3) % 2 ^ 32 = 4 * ((h + 1) % 2 ^ 30) + (l - 1) := by omega
    rw [e2, xor_four _ _ _ _ hl (by omega), hj]
    have : l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with h | h | h <;> subst h
    · left; simp
    · right; simp
    · left; simp

end IOM.Counts

end

section

namespace IOM.Counts
open IOM

def cB : Block := 0x00000000000000000400000000000000#128

def tL1 : List Block := [
  0x7f6db6d2db6db6db6db6db6492492492#128, 0x7f6db6dadb6db6db6db6db6492492492#128,
  0x81b6db776db6db6db6db6dadb6db6db6#128, 0x81b6db676db6db6db6db6dadb6db6db6#128,
  0xbe00003c000000000000003fffffffff#128, 0xbe00001c000000000000003fffffffff#128,
  0xc16db6aadb6db6db6db6db1b6db6db6d#128, 0xc16db6eadb6db6db6db6db1b6db6db6d#128,
  0x3fb6db876db6db6db6db6d5249249249#128, 0x3fb6db076db6db6db6db6d5249249249#128,
  0x000001dc00000000000001c000000000#128, 0x000000dc00000000000001c000000000#128,
  0x7f6db56adb6db6db6db6d8e492492492#128, 0x7f6db76adb6db6db6db6d8e492492492#128,
  0x81b6dc076db6db6db6db6aadb6db6db6#128, 0x81b6d8076db6db6db6db6aadb6db6db6#128,
  0xbe000edc0000000000000e3fffffffff#128, 0xbe0006dc0000000000000e3fffffffff#128,
  0xc16dab6adb6db6db6db6c71b6db6db6d#128, 0xc16dbb6adb6db6db6db6c71b6db6db6d#128,
  0x3fb6e0076db6db6db6db555249249249#128, 0x3fb6c0076db6db6db6db555249249249#128,
  0x000076dc00000000000071c000000000#128, 0x000036dc00000000000071c000000000#128,
  0x7f6d5b6adb6db6db6db638e492492492#128, 0x7f6ddb6adb6db6db6db638e492492492#128,
  0x81b700076db6db6db6daaaadb6db6db6#128, 0x81b600076db6db6db6daaaadb6db6db6#128,
  0xbe03b6dc0000000000038e3fffffffff#128, 0xbe01b6dc0000000000038e3fffffffff#128,
  0xc16adb6adb6db6db6db1c71b6db6db6d#128, 0x00000004000000000000000000000000#128]

def tL2 : List Block := [
  0x7f6db6d6db6db6db6db6db6492492492#128, 0x7f6db6dedb6db6db6db6db6492492492#128,
  0x81b6db736db6db6db6db6dadb6db6db6#128, 0x81b6db636db6db6db6db6dadb6db6db6#128,
  0xbe000038000000000000003fffffffff#128, 0xbe000018000000000000003fffffffff#128,
  0xc16db6aedb6db6db6db6db1b6db6db6d#128, 0xc16db6eedb6db6db6db6db1b6db6db6d#128,
  0x3fb6db836db6db6db6db6d5249249249#128, 0x3fb6db036db6db6db6db6d5249249249#128,
  0x000001d800000000000001c000000000#128, 0x000000d800000000000001c000000000#128,
  0x7f6db56edb6db6db6db6d8e492492492#128, 0x7f6db76edb6db6db6db6d8e492492492#128,
  0x81b6dc036db6db6db6db6aadb6db6db6#128, 0x81b6d8036db6db6db6db6aadb6db6db6#128,
  0xbe000ed80000000000000e3fffffffff#128, 0xbe0006d80000000000000e3fffffffff#128,
  0xc16dab6edb6db6db6db6c71b6db6db6d#128, 0xc16dbb6edb6db6db6db6c71b6db6db6d#128,
  0x3fb6e0036db6db6db6db555249249249#128, 0x3fb6c0036db6db6db6db555249249249#128,
  0x000076d800000000000071c000000000#128, 0x000036d800000000000071c000000000#128,
  0x7f6d5b6edb6db6db6db638e492492492#128, 0x7f6ddb6edb6db6db6db638e492492492#128,
  0x81b700036db6db6db6daaaadb6db6db6#128, 0x81b600036db6db6db6daaaadb6db6db6#128,
  0xbe03b6d80000000000038e3fffffffff#128, 0xbe01b6d80000000000038e3fffffffff#128,
  0xc16adb6edb6db6db6db1c71b6db6db6d#128]

def tL4 : List Block := [
  0xbe076db80000000000071c7fffffffff#128, 0xc16c000edb6db6db6db5555b6db6db6d#128,
  0xc16e000edb6db6db6db5555b6db6db6d#128, 0xfedbb6d5b6db6db6db6c71c924924924#128,
  0xfedab6d5b6db6db6db6c71c924924924#128, 0x00006db8000000000000e38000000000#128,
  0x0000edb8000000000000e38000000000#128, 0x7f6d800edb6db6db6db6aaa492492492#128,
  0x7f6dc00edb6db6db6db6aaa492492492#128, 0x40db76d5b6db6db6db6d8e36db6db6db#128,
  0x40db56d5b6db6db6db6d8e36db6db6db#128, 0xbe000db80000000000001c7fffffffff#128,
  0xbe001db80000000000001c7fffffffff#128, 0xc16db00edb6db6db6db6d55b6db6db6d#128,
  0xc16db80edb6db6db6db6d55b6db6db6d#128, 0xfedb6ed5b6db6db6db6db1c924924924#128,
  0xfedb6ad5b6db6db6db6db1c924924924#128, 0x000001b8000000000000038000000000#128,
  0x000003b8000000000000038000000000#128, 0x7f6db60edb6db6db6db6daa492492492#128,
  0x7f6db70edb6db6db6db6daa492492492#128, 0x40db6dd5b6db6db6db6db636db6db6db#128,
  0x40db6d55b6db6db6db6db636db6db6db#128, 0xbe000038000000000000007fffffffff#128,
  0xbe000078000000000000007fffffffff#128, 0xc16db6cedb6db6db6db6db5b6db6db6d#128,
  0xc16db6eedb6db6db6db6db5b6db6db6d#128, 0xfedb6db5b6db6db6db6db6c924924924#128,
  0xfedb6da5b6db6db6db6db6c924924924#128, 0x00000008000000000000000000000000#128]

def tL3 : List Block := [
  0x7f6db6d2db6db6db6db6db6492492492#128, 0x0000000c000000000000000000000000#128,
  0xfedb6da1b6db6db6db6db6c924924924#128, 0xfedb6db1b6db6db6db6db6c924924924#128,
  0xc16db6eadb6db6db6db6db5b6db6db6d#128, 0xc16db6cadb6db6db6db6db5b6db6db6d#128,
  0xbe00007c000000000000007fffffffff#128, 0xbe00003c000000000000007fffffffff#128,
  0x40db6d51b6db6db6db6db636db6db6db#128, 0x40db6dd1b6db6db6db6db636db6db6db#128,
  0x7f6db70adb6db6db6db6daa492492492#128, 0x7f6db60adb6db6db6db6daa492492492#128,
  0x000003bc000000000000038000000000#128, 0x000001bc000000000000038000000000#128,
  0xfedb6ad1b6db6db6db6db1c924924924#128, 0xfedb6ed1b6db6db6db6db1c924924924#128,
  0xc16db80adb6db6db6db6d55b6db6db6d#128, 0xc16db00adb6db6db6db6d55b6db6db6d#128,
  0xbe001dbc0000000000001c7fffffffff#128, 0xbe000dbc0000000000001c7fffffffff#128,
  0x40db56d1b6db6db6db6d8e36db6db6db#128, 0x40db76d1b6db6db6db6d8e36db6db6db#128,
  0x7f6dc00adb6db6db6db6aaa492492492#128, 0x7f6d800adb6db6db6db6aaa492492492#128,
  0x0000edbc000000000000e38000000000#128, 0x00006dbc000000000000e38000000000#128,
  0xfedab6d1b6db6db6db6c71c924924924#128, 0xfedbb6d1b6db6db6db6c71c924924924#128,
  0xc16e000adb6db6db6db5555b6db6db6d#128, 0xc16c000adb6db6db6db5555b6db6db6d#128,
  0xbe076dbc0000000000071c7fffffffff#128, 0x7f6db6dadb6db6db6db6db6492492492#128,
  0x81b6db776db6db6db6db6dadb6db6db6#128, 0x81b6db676db6db6db6db6dadb6db6db6#128,
  0xbe00003c000000000000003fffffffff#128, 0xbe00001c000000000000003fffffffff#128,
  0xc16db6aadb6db6db6db6db1b6db6db6d#128, 0xc16db6eadb6db6db6db6db1b6db6db6d#128,
  0x3fb6db876db6db6db6db6d5249249249#128, 0x3fb6db076db6db6db6db6d5249249249#128,
  0x000001dc00000000000001c000000000#128, 0x000000dc00000000000001c000000000#128,
  0x7f6db56adb6db6db6db6d8e492492492#128, 0x7f6db76adb6db6db6db6d8e492492492#128,
  0x81b6dc076db6db6db6db6aadb6db6db6#128, 0x81b6d8076db6db6db6db6aadb6db6db6#128,
  0xbe000edc0000000000000e3fffffffff#128, 0xbe0006dc0000000000000e3fffffffff#128,
  0xc16dab6adb6db6db6db6c71b6db6db6d#128, 0xc16dbb6adb6db6db6db6c71b6db6db6d#128,
  0x3fb6e0076db6db6db6db555249249249#128, 0x3fb6c0076db6db6db6db555249249249#128,
  0x000076dc00000000000071c000000000#128, 0x000036dc00000000000071c000000000#128,
  0x7f6d5b6adb6db6db6db638e492492492#128, 0x7f6ddb6adb6db6db6db638e492492492#128,
  0x81b700076db6db6db6daaaadb6db6db6#128, 0x81b600076db6db6db6daaaadb6db6db6#128,
  0xbe03b6dc0000000000038e3fffffffff#128, 0xbe01b6dc0000000000038e3fffffffff#128,
  0xc16adb6adb6db6db6db1c71b6db6db6d#128]

def cInv : Block := 0x680000000000001b4563df92ea7081b4#128

theorem cInv_cB : gmulC cInv cB = 1#128 <<< 127 := by decide +kernel

theorem tbl1_ok : (List.range 32).all (fun i => tL1.any (fun L =>
    gmulC cB (gmulC L L) == BitVec.ofNat 128 (2 ^ (i + 1) - 1))) = true := by decide +kernel

theorem tbl2_ok : (List.range 31).all (fun i => tL2.any (fun L =>
    gmulC cB (gmulC L L) == BitVec.ofNat 128 (2 * (2 ^ (i + 1) - 1)))) = true := by decide +kernel

theorem tbl4_ok : (List.range 30).all (fun i => tL4.any (fun L =>
    gmulC cB (gmulC L L) == BitVec.ofNat 128 (4 * (2 ^ (i + 1) - 1)))) = true := by decide +kernel

theorem tbl3_ok : tL3.any (fun L => gmulC cB (gmulC L L) == BitVec.ofNat 128 3) = true ∧
    (List.range 30).all (fun i => tL3.any (fun L =>
      gmulC cB (gmulC L L) == BitVec.ofNat 128 (4 * (2 ^ (i + 1) - 1) + 1))) = true ∧
    (List.range 30).all (fun i => tL3.any (fun L =>
      gmulC cB (gmulC L L) == BitVec.ofNat 128 (4 * (2 ^ (i + 1) - 1) + 3))) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end IOM.Counts

end

section

namespace IOM.Counts
open IOM Polynomial

theorem toPoly_gone : toPoly gone = 1 := by
  ext j
  rw [coeff_toPoly, coeff_one]
  by_cases h : j < 128
  · have : ∀ i : Fin 128, gone.getMsbD i = decide (i.val = 0) := by decide +kernel
    have := this ⟨j, h⟩
    simp only at this
    rw [this]
    by_cases h0 : j = 0 <;> simp [h, h0, Ne.symm]
  · have : j ≠ 0 := by omega
    simp [h, this, Ne.symm]

theorem phi_gone : phi gone = 1 := by
  unfold phi; rw [toPoly_gone, map_one]

theorem gpow_two (L : Block) : gpow L 2 = gmulC L L := by
  apply phi_injective
  unfold gpow
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  rw [phi_gmulC, phi_gmul, phi_gmul, phi_gone]; ring

theorem blockLen_nil : blockLen 128 ([] : Bits) = 0 := by simp [blockLen]

theorem blockLen_ex (N : Bits) (h : N.length = 72) : blockLen 128 N = 1 := by
  unfold blockLen; rw [h]
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

theorem ghash_fold (L : Block) (l : List Bits) (init : Block) :
    l.foldl (fun Y Xj => gmul L (Y ^^^ Block.ofBits Xj)) init =
      (l.map Block.ofBits).foldl (fun Y b => gmul L (Y ^^^ b)) init := by
  rw [List.foldl_map]

theorem ghash_exN1 (L : Block) : ghash L [] exN₁ =
    gmul L (gmul L 0x00000000000000000200000000000000#128 ^^^ 0x48#128) := by
  have h1 : exN₁.length = 72 := by simp [exN₁, zeros]
  unfold ghash
  simp only [blockLen_nil, blockLen_ex _ h1, h1]
  rw [ghash_fold]
  have : (((([] : Bits) ++ zeros (128 * 0 - ([] : Bits).length) ++ exN₁ ++ zeros (128 * 1 - 72)) ++
      str 64 ([] : Bits).length ++ str 64 72).toChunks 128).map Block.ofBits =
      [0x00000000000000000200000000000000#128, 0x48#128] := by decide +kernel
  rw [this]
  simp [List.foldl, BitVec.zero_xor]

theorem ghash_exN2 (L : Block) : ghash L [] exN₂ =
    gmul L (gmul L 0x00000000000000000600000000000000#128 ^^^ 0x48#128) := by
  have h1 : exN₂.length = 72 := by simp [exN₂, zeros]
  unfold ghash
  simp only [blockLen_nil, blockLen_ex _ h1, h1]
  rw [ghash_fold]
  have : (((([] : Bits) ++ zeros (128 * 0 - ([] : Bits).length) ++ exN₂ ++ zeros (128 * 1 - 72)) ++
      str 64 ([] : Bits).length ++ str 64 72).toChunks 128).map Block.ofBits =
      [0x00000000000000000600000000000000#128, 0x48#128] := by decide +kernel
  rw [this]
  simp [List.foldl, BitVec.zero_xor]

theorem xor3 {n : ℕ} (a d w : BitVec n) : (a ^^^ d) ^^^ w = 0 ↔ a ^^^ w = d := by
  have : (a ^^^ d) ^^^ w = (a ^^^ w) ^^^ d := by
    rw [BitVec.xor_assoc, BitVec.xor_comm d w, ← BitVec.xor_assoc]
  rw [this]
  constructor
  · intro h
    calc a ^^^ w = ((a ^^^ w) ^^^ d) ^^^ d := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      _ = 0 ^^^ d := by rw [h]
      _ = d := BitVec.zero_xor
  · intro h; rw [h, BitVec.xor_self]; rfl

def U1b : Block := 0x00000000000000000200000000000000#128
def U2b : Block := 0x00000000000000000600000000000000#128
def Vb : Block := 0x48#128

theorem cB_eq : cB = U1b ^^^ U2b := by decide +kernel

theorem ghash_Z1 (L : Block) : ghash L [] exN₁ = gmulC U1b (gmulC L L) ^^^ gmulC Vb L := by
  apply phi_injective
  rw [ghash_exN1]
  change phi (gmul L (gmul L U1b ^^^ Vb)) = _
  simp only [phi_xor, phi_gmulC, phi_gmul]; ring

theorem ghash_Z2 (L : Block) : ghash L [] exN₂ = gmulC U2b (gmulC L L) ^^^ gmulC Vb L := by
  apply phi_injective
  rw [ghash_exN2]
  change phi (gmul L (gmul L U2b ^^^ Vb)) = _
  simp only [phi_xor, phi_gmulC, phi_gmul]; ring

theorem Z_xor_W (L : Block) : (gmulC U1b (gmulC L L) ^^^ gmulC Vb L) ^^^ (gmulC U2b (gmulC L L) ^^^ gmulC Vb L) =
    gmulC cB (gmulC L L) := by
  apply phi_injective
  rw [cB_eq]
  simp only [phi_xor, phi_gmulC]
  have := rg_two
  linear_combination (phi Vb * phi L) * this

abbrev Eqr (r : ℕ) (L : Block) : Prop :=
  inc^[r] (gmulC U1b (gmulC L L) ^^^ gmulC Vb L) ^^^ (gmulC U2b (gmulC L L) ^^^ gmulC Vb L) = 0

theorem eqr_iff (r : ℕ) (L : Block) : Eqr r L ↔ gmulC cB (gmulC L L) =
    BitVec.ofNat 128 (((gmulC U1b (gmulC L L) ^^^ gmulC Vb L).toNat % 2 ^ 32) ^^^
      (((gmulC U1b (gmulC L L) ^^^ gmulC Vb L).toNat % 2 ^ 32 + r) % 2 ^ 32)) := by
  unfold Eqr
  rw [incIter_xor, xor3, Z_xor_W]

def chk (r : ℕ) (L : Block) : Bool :=
  gmulC cB (gmulC L L) == BitVec.ofNat 128 (((gmulC U1b (gmulC L L) ^^^ gmulC Vb L).toNat % 2 ^ 32) ^^^
      (((gmulC U1b (gmulC L L) ^^^ gmulC Vb L).toNat % 2 ^ 32 + r) % 2 ^ 32))

theorem eqr_chk (r : ℕ) (L : Block) : Eqr r L ↔ chk r L = true := by
  rw [eqr_iff]; unfold chk; simp

theorem cB_unique {L L' : Block} (h : gmulC cB (gmulC L L) = gmulC cB (gmulC L' L')) : L = L' := by
  apply phi_sq_inj
  have h1 : phi cInv * phi cB = 1 := by
    rw [← phi_gmulC]; exact (congrArg phi cInv_cB).trans phi_gone
  have h2 := congrArg phi h
  simp only [phi_gmulC] at h2 ⊢
  calc phi L * phi L = (phi cInv * phi cB) * (phi L * phi L) := by rw [h1]; ring
    _ = phi cInv * (phi cB * (phi L * phi L)) := by ring
    _ = phi cInv * (phi cB * (phi L' * phi L')) := by rw [h2]
    _ = (phi cInv * phi cB) * (phi L' * phi L') := by ring
    _ = phi L' * phi L' := by rw [h1]; ring

theorem list_of_tbl {l : List Block} {n : ℕ} {f : ℕ → ℕ}
    (h : (List.range n).all (fun i => l.any (fun L =>
      gmulC cB (gmulC L L) == BitVec.ofNat 128 (f i))) = true)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n) {L : Block}
    (hL : gmulC cB (gmulC L L) = BitVec.ofNat 128 (f (j - 1))) : L ∈ l := by
  have := List.all_eq_true.1 h (j - 1) (List.mem_range.2 (by omega))
  obtain ⟨L', hL', hq⟩ := List.any_eq_true.1 this
  have hq' : gmulC cB (gmulC L' L') = BitVec.ofNat 128 (f (j - 1)) := by simpa using hq
  have : L = L' := cB_unique (hL.trans hq'.symm)
  rw [this]; exact hL'

theorem sol1 (L : Block) : Eqr 1 L ↔ L ∈ tL1 := by
  constructor
  · intro h
    rw [eqr_iff] at h
    obtain ⟨j, hj1, hj2, hj⟩ := carry_r1 _ (Nat.mod_lt _ (by norm_num))
    rw [hj] at h
    refine list_of_tbl (f := fun i => 2 ^ (i + 1) - 1) tbl1_ok hj1 hj2 ?_
    rw [h]; show _ = BitVec.ofNat 128 (2 ^ (j - 1 + 1) - 1); rw [Nat.sub_add_cancel hj1]
  · intro h
    have : tL1.all (chk 1) = true := by decide +kernel
    exact (eqr_chk 1 L).2 (List.all_eq_true.1 this L h)

end IOM.Counts

end

section

namespace IOM.Counts
open IOM

theorem sol2 (L : Block) : Eqr 2 L ↔ L ∈ tL2 := by
  constructor
  · intro h
    rw [eqr_iff] at h
    obtain ⟨j, hj1, hj2, hj⟩ := carry_r2 _ (Nat.mod_lt _ (by norm_num))
    rw [hj] at h
    refine list_of_tbl (f := fun i => 2 * (2 ^ (i + 1) - 1)) tbl2_ok hj1 hj2 ?_
    rw [h]; show _ = BitVec.ofNat 128 (2 * (2 ^ (j - 1 + 1) - 1)); rw [Nat.sub_add_cancel hj1]
  · intro h
    have : tL2.all (chk 2) = true := by decide +kernel
    exact (eqr_chk 2 L).2 (List.all_eq_true.1 this L h)

theorem sol4 (L : Block) : Eqr 4 L ↔ L ∈ tL4 := by
  constructor
  · intro h
    rw [eqr_iff] at h
    obtain ⟨j, hj1, hj2, hj⟩ := carry_r4 _ (Nat.mod_lt _ (by norm_num))
    rw [hj] at h
    refine list_of_tbl (f := fun i => 4 * (2 ^ (i + 1) - 1)) tbl4_ok hj1 hj2 ?_
    rw [h]; show _ = BitVec.ofNat 128 (4 * (2 ^ (j - 1 + 1) - 1)); rw [Nat.sub_add_cancel hj1]
  · intro h
    have : tL4.all (chk 4) = true := by decide +kernel
    exact (eqr_chk 4 L).2 (List.all_eq_true.1 this L h)

theorem no3 (L : Block) : ¬ Eqr 3 L := by
  have hall0 : tL3.all (fun L => !chk 3 L) = true := by decide +kernel
  have hall : ∀ L ∈ tL3, ¬ Eqr 3 L := by
    intro L hL h
    have := List.all_eq_true.1 hall0 L hL
    rw [(eqr_chk 3 L).1 h] at this
    simp at this
  intro h
  have hL : L ∈ tL3 := by
    rw [eqr_iff] at h
    rcases carry_r3 _ (Nat.mod_lt _ (by norm_num)) with ⟨_, hj⟩ | ⟨j, hj1, hj2, hj | hj⟩
    · rw [hj] at h
      have := tbl3_ok.1
      obtain ⟨L', hL', hq⟩ := List.any_eq_true.1 this
      have hq' : gmulC cB (gmulC L' L') = BitVec.ofNat 128 3 := by simpa using hq
      have : L = L' := cB_unique (h.trans hq'.symm)
      rw [this]; exact hL'
    · rw [hj] at h
      refine list_of_tbl (f := fun i => 4 * (2 ^ (i + 1) - 1) + 1) tbl3_ok.2.1 hj1 hj2 ?_
      rw [h]; show _ = BitVec.ofNat 128 (4 * (2 ^ (j - 1 + 1) - 1) + 1); rw [Nat.sub_add_cancel hj1]
    · rw [hj] at h
      refine list_of_tbl (f := fun i => 4 * (2 ^ (i + 1) - 1) + 3) tbl3_ok.2.2 hj1 hj2 ?_
      rw [h]; show _ = BitVec.ofNat 128 (4 * (2 ^ (j - 1 + 1) - 1) + 3); rw [Nat.sub_add_cancel hj1]
  exact hall L hL h

end IOM.Counts

end

section

namespace IOM.Counts
open IOM

theorem coll_iff (r : ℕ) (L : Block) : Coll L r exN₁ exN₂ ↔ Eqr r L := by
  unfold Coll; rw [ghash_Z1, ghash_Z2]

theorem stmt_iff (r : ℕ) (L : Block) :
    (inc^[r] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0) ↔ Eqr r L := by
  simp only [gmul_eq_gmulC, gpow_two]; exact Iff.rfl

theorem set1 : {L : Block | Eqr 1 L} = ↑tL1.toFinset := by ext L; simp [sol1]
theorem set2 : {L : Block | Eqr 2 L} = ↑tL2.toFinset := by ext L; simp [sol2]
theorem set4 : {L : Block | Eqr 4 L} = ↑tL4.toFinset := by ext L; simp [sol4]

theorem card2 : tL2.toFinset.card = 31 := by decide +kernel
theorem card4 : tL4.toFinset.card = 30 := by decide +kernel

theorem eq_6_main :
    (∀ L : Block, Coll L 2 exN₁ exN₂ ↔
      inc^[2] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0) ∧
    (∀ L : Block, Coll L 4 exN₁ exN₂ ↔
      inc^[4] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0) ∧
    {L : Block | inc^[2] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      ({0x7f6db6d6db6db6db6db6db6492492492#128, 0x7f6db6dedb6db6db6db6db6492492492#128,
      0x81b6db736db6db6db6db6dadb6db6db6#128, 0x81b6db636db6db6db6db6dadb6db6db6#128,
      0xbe000038000000000000003fffffffff#128, 0xbe000018000000000000003fffffffff#128,
      0xc16db6aedb6db6db6db6db1b6db6db6d#128, 0xc16db6eedb6db6db6db6db1b6db6db6d#128,
      0x3fb6db836db6db6db6db6d5249249249#128, 0x3fb6db036db6db6db6db6d5249249249#128,
      0x000001d800000000000001c000000000#128, 0x000000d800000000000001c000000000#128,
      0x7f6db56edb6db6db6db6d8e492492492#128, 0x7f6db76edb6db6db6db6d8e492492492#128,
      0x81b6dc036db6db6db6db6aadb6db6db6#128, 0x81b6d8036db6db6db6db6aadb6db6db6#128,
      0xbe000ed80000000000000e3fffffffff#128, 0xbe0006d80000000000000e3fffffffff#128,
      0xc16dab6edb6db6db6db6c71b6db6db6d#128, 0xc16dbb6edb6db6db6db6c71b6db6db6d#128,
      0x3fb6e0036db6db6db6db555249249249#128, 0x3fb6c0036db6db6db6db555249249249#128,
      0x000076d800000000000071c000000000#128, 0x000036d800000000000071c000000000#128,
      0x7f6d5b6edb6db6db6db638e492492492#128, 0x7f6ddb6edb6db6db6db638e492492492#128,
      0x81b700036db6db6db6daaaadb6db6db6#128, 0x81b600036db6db6db6daaaadb6db6db6#128,
      0xbe03b6d80000000000038e3fffffffff#128, 0xbe01b6d80000000000038e3fffffffff#128,
      0xc16adb6edb6db6db6db1c71b6db6db6d#128} : Set Block) ∧
    {L : Block | inc^[4] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      ({0xbe076db80000000000071c7fffffffff#128, 0xc16c000edb6db6db6db5555b6db6db6d#128,
      0xc16e000edb6db6db6db5555b6db6db6d#128, 0xfedbb6d5b6db6db6db6c71c924924924#128,
      0xfedab6d5b6db6db6db6c71c924924924#128, 0x00006db8000000000000e38000000000#128,
      0x0000edb8000000000000e38000000000#128, 0x7f6d800edb6db6db6db6aaa492492492#128,
      0x7f6dc00edb6db6db6db6aaa492492492#128, 0x40db76d5b6db6db6db6d8e36db6db6db#128,
      0x40db56d5b6db6db6db6d8e36db6db6db#128, 0xbe000db80000000000001c7fffffffff#128,
      0xbe001db80000000000001c7fffffffff#128, 0xc16db00edb6db6db6db6d55b6db6db6d#128,
      0xc16db80edb6db6db6db6d55b6db6db6d#128, 0xfedb6ed5b6db6db6db6db1c924924924#128,
      0xfedb6ad5b6db6db6db6db1c924924924#128, 0x000001b8000000000000038000000000#128,
      0x000003b8000000000000038000000000#128, 0x7f6db60edb6db6db6db6daa492492492#128,
      0x7f6db70edb6db6db6db6daa492492492#128, 0x40db6dd5b6db6db6db6db636db6db6db#128,
      0x40db6d55b6db6db6db6db636db6db6db#128, 0xbe000038000000000000007fffffffff#128,
      0xbe000078000000000000007fffffffff#128, 0xc16db6cedb6db6db6db6db5b6db6db6d#128,
      0xc16db6eedb6db6db6db6db5b6db6db6d#128, 0xfedb6db5b6db6db6db6db6c924924924#128,
      0xfedb6da5b6db6db6db6db6c924924924#128, 0x00000008000000000000000000000000#128} : Set Block) ∧
    {L : Block | Coll L 2 exN₁ exN₂}.ncard = 31 ∧ {L : Block | Coll L 4 exN₁ exN₂}.ncard = 30 ∧
    Disjoint {L : Block | Coll L 1 exN₁ exN₂} {L | Coll L 2 exN₁ exN₂} ∧
    Disjoint {L : Block | Coll L 1 exN₁ exN₂} {L | Coll L 4 exN₁ exN₂} ∧
    Disjoint {L : Block | Coll L 2 exN₁ exN₂} {L | Coll L 4 exN₁ exN₂} ∧
    (∀ r ∈ ({1, 2, 4} : Finset ℕ), ¬ Coll 0 r exN₁ exN₂) ∧ Coll 0 0 exN₁ exN₂ ∧
    (94 : ℝ) / 2 ^ 128 ≤
      probL (fun L => Coll L 0 exN₁ exN₂ ∨ Coll L 1 exN₁ exN₂ ∨ Coll L 2 exN₁ exN₂ ∨
        Coll L 4 exN₁ exN₂) ∧
    ∀ L : Block, ¬ Coll L 3 exN₁ exN₂ := by
  have e2 : {L : Block | Coll L 2 exN₁ exN₂} = {L : Block | Eqr 2 L} := by
    ext L; exact coll_iff 2 L
  have e4 : {L : Block | Coll L 4 exN₁ exN₂} = {L : Block | Eqr 4 L} := by
    ext L; exact coll_iff 4 L
  have e1 : {L : Block | Coll L 1 exN₁ exN₂} = {L : Block | Eqr 1 L} := by
    ext L; exact coll_iff 1 L
  have eq2 : {L : Block | inc^[2] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      {L : Block | Eqr 2 L} := by
    ext L; exact stmt_iff 2 L
  have eq4 : {L : Block | inc^[4] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      {L : Block | Eqr 4 L} := by
    ext L; exact stmt_iff 4 L
  refine ⟨fun L => by rw [coll_iff]; exact (stmt_iff 2 L).symm,
    fun L => by rw [coll_iff]; exact (stmt_iff 4 L).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq2]; ext L; rw [Set.mem_setOf_eq, sol2]; simp [tL2]
  · rw [eq4]; ext L; rw [Set.mem_setOf_eq, sol4]; simp [tL4]
  · rw [e2, set2, Set.ncard_coe_finset, card2]
  · rw [e4, set4, Set.ncard_coe_finset, card4]
  · rw [e1, e2, set1, set2, Finset.disjoint_coe]; decide +kernel
  · rw [e1, e4, set1, set4, Finset.disjoint_coe]; decide +kernel
  · rw [e2, e4, set2, set4, Finset.disjoint_coe]; decide +kernel
  · intro r hr
    rw [coll_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · rw [eqr_chk]; decide +kernel
    · rw [eqr_chk]; decide +kernel
    · rw [eqr_chk]; decide +kernel
  · rw [coll_iff]; unfold Eqr; decide +kernel
  · unfold probL
    have hsub : (↑(insert (0 : Block) (tL1.toFinset ∪ tL2.toFinset ∪ tL4.toFinset)) : Set Block) ⊆
        {L : Block | Coll L 0 exN₁ exN₂ ∨ Coll L 1 exN₁ exN₂ ∨ Coll L 2 exN₁ exN₂ ∨ Coll L 4 exN₁ exN₂} := by
      intro L hL
      simp only [Finset.coe_insert, Finset.coe_union, List.coe_toFinset, Set.mem_insert_iff, Set.mem_union,
        Set.mem_setOf_eq] at hL ⊢
      rcases hL with rfl | (h1 | h2) | h4
      · left; rw [coll_iff]; unfold Eqr; decide +kernel
      · right; left; rw [coll_iff, sol1]; exact h1
      · right; right; left; rw [coll_iff, sol2]; exact h2
      · right; right; right; rw [coll_iff, sol4]; exact h4
    have hc : (insert (0 : Block) (tL1.toFinset ∪ tL2.toFinset ∪ tL4.toFinset)).card = 94 := by decide +kernel
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hc] at this
    have h2 : ((94 : ℕ) : ℝ) ≤ (({L : Block | Coll L 0 exN₁ exN₂ ∨ Coll L 1 exN₁ exN₂ ∨ Coll L 2 exN₁ exN₂ ∨ Coll L 4 exN₁ exN₂}.ncard : ℕ) : ℝ) := by
      exact_mod_cast this
    simpa using div_le_div_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 2 ^ 128)
  · intro L; rw [coll_iff]; exact no3 L

end IOM.Counts

end

open IOM

theorem solution :
    (∀ L : Block, Coll L 2 exN₁ exN₂ ↔
      inc^[2] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0) ∧
    (∀ L : Block, Coll L 4 exN₁ exN₂ ↔
      inc^[4] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0) ∧
    {L : Block | inc^[2] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      ({0x7f6db6d6db6db6db6db6db6492492492#128, 0x7f6db6dedb6db6db6db6db6492492492#128,
      0x81b6db736db6db6db6db6dadb6db6db6#128, 0x81b6db636db6db6db6db6dadb6db6db6#128,
      0xbe000038000000000000003fffffffff#128, 0xbe000018000000000000003fffffffff#128,
      0xc16db6aedb6db6db6db6db1b6db6db6d#128, 0xc16db6eedb6db6db6db6db1b6db6db6d#128,
      0x3fb6db836db6db6db6db6d5249249249#128, 0x3fb6db036db6db6db6db6d5249249249#128,
      0x000001d800000000000001c000000000#128, 0x000000d800000000000001c000000000#128,
      0x7f6db56edb6db6db6db6d8e492492492#128, 0x7f6db76edb6db6db6db6d8e492492492#128,
      0x81b6dc036db6db6db6db6aadb6db6db6#128, 0x81b6d8036db6db6db6db6aadb6db6db6#128,
      0xbe000ed80000000000000e3fffffffff#128, 0xbe0006d80000000000000e3fffffffff#128,
      0xc16dab6edb6db6db6db6c71b6db6db6d#128, 0xc16dbb6edb6db6db6db6c71b6db6db6d#128,
      0x3fb6e0036db6db6db6db555249249249#128, 0x3fb6c0036db6db6db6db555249249249#128,
      0x000076d800000000000071c000000000#128, 0x000036d800000000000071c000000000#128,
      0x7f6d5b6edb6db6db6db638e492492492#128, 0x7f6ddb6edb6db6db6db638e492492492#128,
      0x81b700036db6db6db6daaaadb6db6db6#128, 0x81b600036db6db6db6daaaadb6db6db6#128,
      0xbe03b6d80000000000038e3fffffffff#128, 0xbe01b6d80000000000038e3fffffffff#128,
      0xc16adb6edb6db6db6db1c71b6db6db6d#128} : Set Block) ∧
    {L : Block | inc^[4] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      ({0xbe076db80000000000071c7fffffffff#128, 0xc16c000edb6db6db6db5555b6db6db6d#128,
      0xc16e000edb6db6db6db5555b6db6db6d#128, 0xfedbb6d5b6db6db6db6c71c924924924#128,
      0xfedab6d5b6db6db6db6c71c924924924#128, 0x00006db8000000000000e38000000000#128,
      0x0000edb8000000000000e38000000000#128, 0x7f6d800edb6db6db6db6aaa492492492#128,
      0x7f6dc00edb6db6db6db6aaa492492492#128, 0x40db76d5b6db6db6db6d8e36db6db6db#128,
      0x40db56d5b6db6db6db6d8e36db6db6db#128, 0xbe000db80000000000001c7fffffffff#128,
      0xbe001db80000000000001c7fffffffff#128, 0xc16db00edb6db6db6db6d55b6db6db6d#128,
      0xc16db80edb6db6db6db6d55b6db6db6d#128, 0xfedb6ed5b6db6db6db6db1c924924924#128,
      0xfedb6ad5b6db6db6db6db1c924924924#128, 0x000001b8000000000000038000000000#128,
      0x000003b8000000000000038000000000#128, 0x7f6db60edb6db6db6db6daa492492492#128,
      0x7f6db70edb6db6db6db6daa492492492#128, 0x40db6dd5b6db6db6db6db636db6db6db#128,
      0x40db6d55b6db6db6db6db636db6db6db#128, 0xbe000038000000000000007fffffffff#128,
      0xbe000078000000000000007fffffffff#128, 0xc16db6cedb6db6db6db6db5b6db6db6d#128,
      0xc16db6eedb6db6db6db6db5b6db6db6d#128, 0xfedb6db5b6db6db6db6db6c924924924#128,
      0xfedb6da5b6db6db6db6db6c924924924#128, 0x00000008000000000000000000000000#128} : Set Block) ∧
    {L : Block | Coll L 2 exN₁ exN₂}.ncard = 31 ∧ {L : Block | Coll L 4 exN₁ exN₂}.ncard = 30 ∧
    Disjoint {L : Block | Coll L 1 exN₁ exN₂} {L | Coll L 2 exN₁ exN₂} ∧
    Disjoint {L : Block | Coll L 1 exN₁ exN₂} {L | Coll L 4 exN₁ exN₂} ∧
    Disjoint {L : Block | Coll L 2 exN₁ exN₂} {L | Coll L 4 exN₁ exN₂} ∧
    (∀ r ∈ ({1, 2, 4} : Finset ℕ), ¬ Coll 0 r exN₁ exN₂) ∧ Coll 0 0 exN₁ exN₂ ∧
    (94 : ℝ) / 2 ^ 128 ≤
      probL (fun L => Coll L 0 exN₁ exN₂ ∨ Coll L 1 exN₁ exN₂ ∨ Coll L 2 exN₁ exN₂ ∨
        Coll L 4 exN₁ exN₂) ∧
    ∀ L : Block, ¬ Coll L 3 exN₁ exN₂ := IOM.Counts.eq_6_main
