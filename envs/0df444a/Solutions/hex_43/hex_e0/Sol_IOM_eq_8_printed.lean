-- Prove2me | solution 1 for IOM.eq_8_printed
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-11-27T16:13:47.213728+00:00
-- url     : https://prove2.me/submissions/796bf6ce-f945-473e-a168-50c4acbe2261

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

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

def cInv : Block := 0x680000000000001b4563df92ea7081b4#128

theorem cInv_cB : gmulC cInv cB = 1#128 <<< 127 := by decide +kernel

theorem tbl1_ok : (List.range 32).all (fun i => tL1.any (fun L =>
    gmulC cB (gmulC L L) == BitVec.ofNat 128 (2 ^ (i + 1) - 1))) = true := by decide +kernel

theorem tbl2_ok : (List.range 31).all (fun i => tL2.any (fun L =>
    gmulC cB (gmulC L L) == BitVec.ofNat 128 (2 * (2 ^ (i + 1) - 1)))) = true := by decide +kernel

theorem tbl4_ok : (List.range 30).all (fun i => tL4.any (fun L =>
    gmulC cB (gmulC L L) == BitVec.ofNat 128 (4 * (2 ^ (i + 1) - 1)))) = true := by decide +kernel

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

end IOM.Counts

end

section

namespace IOM.Counts
open IOM

theorem coll_iff (r : ℕ) (L : Block) : Coll L r exN₁ exN₂ ↔ Eqr r L := by
  unfold Coll; rw [ghash_Z1, ghash_Z2]

end IOM.Counts

end

section

namespace IOM.EqEight

open Finset

section aux
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma prod_special (S : Finset α) (g : α → ℕ) (hg : ∀ x ∉ S, g x = Fintype.card β) :
    ∏ x, g x = (Fintype.card β) ^ (Fintype.card α - S.card) * ∏ x ∈ S, g x := by
  rw [← Finset.prod_mul_prod_compl S g]
  have : ∏ x ∈ Sᶜ, g x = ∏ x ∈ Sᶜ, Fintype.card β :=
    Finset.prod_congr rfl (fun x hx => hg x (Finset.mem_compl.mp hx))
  rw [this, Finset.prod_const, Finset.card_compl, mul_comm]

/-- allowed values at point x -/
def A (a0 : α) (L : β) (p : Fin 4 → α) (q : α) (c : β) (x : α) : Finset β :=
  Finset.univ.filter (fun b => (x = q → b = c) ∧ (x = a0 → b = L) ∧ ∀ j, x = p j → b ≠ c)

lemma fiber_card (a0 : α) (L : β) (p : Fin 4 → α) (q : α) (c : β) :
    ((Finset.univ : Finset (α → β)).filter
      (fun E => E q = c ∧ E a0 = L ∧ ∀ j, E (p j) ≠ c)).card
      = ∏ x, (A a0 L p q c x).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext E
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
  constructor
  · rintro ⟨h1, h2, h3⟩ x
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact h1
    · rintro rfl; exact h2
    · rintro j rfl; exact h3 j
  · intro h
    exact ⟨(h q).1 rfl, (h a0).2.1 rfl, fun j => (h (p j)).2.2 j rfl⟩

lemma A_free (a0 : α) (L : β) (p : Fin 4 → α) (q : α) (c : β) (x : α)
    (h1 : x ≠ q) (h2 : x ≠ a0) (h3 : ∀ j, x ≠ p j) :
    (A a0 L p q c x).card = Fintype.card β := by
  have : A a0 L p q c x = Finset.univ := by
    ext b; simp [A, h1, h2, h3]
  rw [this]; simp

lemma A_q (a0 : α) (L : β) (p : Fin 4 → α) (q : α) (c : β)
    (h2 : q ≠ a0) (h3 : ∀ j, q ≠ p j) : (A a0 L p q c q).card = 1 := by
  have : A a0 L p q c q = {c} := by
    ext b; simp [A, h2, h3]
  rw [this]; simp

lemma A_p (a0 : α) (L : β) (p : Fin 4 → α) (q : α) (c : β) (j : Fin 4)
    (h1 : p j ≠ q) (h2 : p j ≠ a0) (hp : Function.Injective p) :
    (A a0 L p q c (p j)).card = Fintype.card β - 1 := by
  have : A a0 L p q c (p j) = Finset.univ.erase c := by
    ext b
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨_, _, h⟩; exact ⟨h j rfl, trivial⟩
    · intro hb
      replace hb := hb.1
      refine ⟨fun h => absurd h h1, fun h => absurd h h2, ?_⟩
      intro i hi
      have := hp hi; subst this; exact hb
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

lemma A_q_a0 (a0 : α) (L : β) (p : Fin 4 → α) (q : α) (c : β)
    (h2 : q = a0) (h3 : ∀ j, q ≠ p j) :
    (A a0 L p q c q).card = if c = L then 1 else 0 := by
  subst h2
  have : A q L p q c q = if c = L then {c} else ∅ := by
    ext b; by_cases hc : c = L <;> simp [A, h3, hc] <;> intro h <;> exact fun e => hc (e ▸ h.symm)
  rw [this]; split_ifs <;> simp

lemma A_p_a0 (a0 : α) (L : β) (p : Fin 4 → α) (q : α) (c : β) (k : Fin 4)
    (h1 : p k ≠ q) (h2 : p k = a0) (hp : Function.Injective p) :
    (A a0 L p q c (p k)).card = if c = L then 0 else 1 := by
  have : A a0 L p q c (p k) = if c = L then ∅ else {L} := by
    ext b
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hc : c = L
    · simp only [hc, if_true, Finset.notMem_empty, iff_false]
      rintro ⟨_, h2', h⟩; exact h k rfl (h2' h2)
    · simp only [hc, if_false, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h, _⟩; exact h h2
      · rintro rfl
        refine ⟨fun h => absurd h h1, fun _ => rfl, ?_⟩
        intro i hi
        have := hp (hi ▸ h2 ▸ rfl : p i = p k) ; subst this; exact fun e => hc e.symm
  rw [this]; split_ifs <;> simp


lemma A_a0 (a0 : α) (L : β) (p : Fin 4 → α) (q : α) (c : β)
    (h1 : a0 ≠ q) (h3 : ∀ j, a0 ≠ p j) : (A a0 L p q c a0).card = 1 := by
  have : A a0 L p q c a0 = {L} := by
    ext b; simp [A, h1, h3]
  rw [this]; simp

lemma sum_cases (a0 : α) (L : β) (p : Fin 4 → α) (hp : Function.Injective p) (q : α)
    (hq : ∀ j, p j ≠ q) :
    5 ≤ Fintype.card α ∧ ∑ c : β, ∏ x, (A a0 L p q c x).card =
      (Fintype.card β - 1) ^ 4 * (Fintype.card β) ^ (Fintype.card α - 5) := by
  set N := Fintype.card β with hN
  set M := Fintype.card α with hM
  set T : Finset α := insert q (Finset.univ.image p) with hT
  have hqT : q ∉ Finset.univ.image p := by simp [hq]
  have hTc : T.card = 5 := by
    rw [hT, Finset.card_insert_of_notMem hqT, Finset.card_image_of_injective _ hp]; simp
  have hTM : T.card ≤ M := Finset.card_le_univ _
  refine ⟨by omega, ?_⟩
  by_cases h0 : a0 ∈ T
  · rw [hT, Finset.mem_insert, Finset.mem_image] at h0
    rcases h0 with h0 | ⟨k, -, hk⟩
    · -- a0 = q
      subst h0
      have key : ∀ c : β, ∏ x, (A a0 L p a0 c x).card
          = N ^ (M - 5) * ((if c = L then 1 else 0) * (N - 1) ^ 4) := by
        intro c
        rw [prod_special T _ (fun x hx => A_free _ _ _ _ _ _ ?_ ?_ ?_), hTc]
        · rw [hT, Finset.prod_insert hqT, Finset.prod_image (fun _ _ _ _ h => hp h),
            A_q_a0 _ _ _ _ _ rfl (fun j => (hq j).symm)]
          congr 2
          rw [Finset.prod_congr rfl (fun j _ => A_p a0 L p a0 c j (hq j) (hq j) hp)]
          simp [hN]
        · intro h; exact hx (by rw [hT]; simp [h])
        · intro h; exact hx (by rw [hT]; simp [h])
        · intro j h; exact hx (by rw [hT]; simp [h])
      simp only [key]
      rw [← Finset.mul_sum]
      simp [mul_comm]
    · -- a0 = p k
      have key : ∀ c : β, ∏ x, (A a0 L p q c x).card
          = N ^ (M - 5) * ((if c = L then 0 else 1) * (N - 1) ^ 3) := by
        intro c
        rw [prod_special T _ (fun x hx => A_free _ _ _ _ _ _ ?_ ?_ ?_), hTc]
        · rw [hT, Finset.prod_insert hqT, Finset.prod_image (fun _ _ _ _ h => hp h),
            A_q _ _ _ _ _ (by rw [← hk]; exact (hq k).symm) (fun j => (hq j).symm),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            A_p_a0 a0 L p q c k (hq k) hk hp,
            Finset.prod_congr rfl (fun j hj => A_p a0 L p q c j (hq j)
              (fun h => (Finset.ne_of_mem_erase hj) (hp (h.trans hk.symm))) hp)]
          simp [hN, hM]
        · intro h; exact hx (by rw [hT]; simp [h])
        · intro h; exact hx (by rw [hT, Finset.mem_insert, Finset.mem_image]; right; exact ⟨k, Finset.mem_univ _, hk.trans h.symm⟩)
        · intro j h; exact hx (by rw [hT]; simp [h])
      simp only [key]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have : ∑ c : β, (if c = L then 0 else 1) = N - 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, zero_add]
        simp [Finset.filter_ne', hN, hM]
      rw [this]; ring
  · have hqa : a0 ≠ q := fun h => h0 (by rw [hT]; simp [h])
    have hpa : ∀ j, a0 ≠ p j := fun j h => h0 (by rw [hT]; simp [h])
    have ha0 : a0 ∉ T := h0
    set S : Finset α := insert a0 T with hS
    have hSc : S.card = 6 := by rw [hS, Finset.card_insert_of_notMem ha0, hTc]
    have hSM : S.card ≤ M := Finset.card_le_univ _
    have key : ∀ c : β, ∏ x, (A a0 L p q c x).card = N ^ (M - 6) * (N - 1) ^ 4 := by
      intro c
      rw [prod_special S _ (fun x hx => A_free _ _ _ _ _ _ ?_ ?_ ?_), hSc]
      · rw [hS, Finset.prod_insert ha0, hT, Finset.prod_insert hqT,
          Finset.prod_image (fun _ _ _ _ h => hp h), A_a0 _ _ _ _ _ hqa hpa,
          A_q _ _ _ _ _ (fun h => hqa h.symm) (fun j => (hq j).symm),
          Finset.prod_congr rfl (fun j _ => A_p a0 L p q c j (hq j) (hpa j).symm hp)]
        simp [hN, hM]
      · intro h; exact hx (by rw [hS, hT]; simp [h])
      · intro h; exact hx (by rw [hS]; simp [h])
      · intro j h; exact hx (by rw [hS, hT]; simp [h])
    simp only [key]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hN]
    have : M - 5 = (M - 6) + 1 := by omega
    rw [this, pow_succ]; ring

end aux

section main
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma card_eq_sum (a0 : α) (L : β) (p : Fin 4 → α) (q : α) :
    ((Finset.univ : Finset (α → β)).filter (fun E => E a0 = L ∧ ∀ j, E (p j) ≠ E q)).card
      = ∑ c : β, ∏ x, (A a0 L p q c x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun E : α → β => E q) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← fiber_card]
  congr 1
  ext E
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1, fun j => h3 ▸ h2 j⟩
  · rintro ⟨h3, h1, h2⟩; exact ⟨⟨h1, fun j => h3 ▸ h2 j⟩, h3⟩

theorem card_noncoll {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a0 : α) (L : β) (p : Fin 4 → α) (hp : Function.Injective p) (q : α) (hq : ∀ j, p j ≠ q) :
    ((Finset.univ : Finset (α → β)).filter (fun E => E a0 = L ∧ ∀ j, E (p j) ≠ E q)).card *
        (Fintype.card β) ^ 4 = (Fintype.card β - 1) ^ 4 * (Fintype.card β) ^ (Fintype.card α - 1) := by
  obtain ⟨h5, h⟩ := sum_cases a0 L p hp q hq
  rw [card_eq_sum, h, mul_assoc, ← pow_add]
  have : Fintype.card α - 5 + 4 = Fintype.card α - 1 := by omega
  rw [mul_comm ((Fintype.card β - 1) ^ 4), this, mul_comm]


lemma card_fixed (a0 : α) (L : β) :
    ((Finset.univ : Finset (α → β)).filter (fun E => E a0 = L)).card
      = (Fintype.card β) ^ (Fintype.card α - 1) := by
  let B : α → Finset β := fun x => if x = a0 then {L} else Finset.univ
  have : ((Finset.univ : Finset (α → β)).filter (fun E => E a0 = L)) = Fintype.piFinset B := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, B]
    constructor
    · intro h x; by_cases hx : x = a0
      · subst hx; simp [h]
      · simp [hx]
    · intro h; have := h a0; simpa using this
  rw [this, Fintype.card_piFinset,
    prod_special (β := β) ({a0} : Finset α) _ (fun x hx => by
      have : x ≠ a0 := by simpa using hx
      simp [B, this])]
  simp [B]

theorem card_coll {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a0 : α) (L : β) (p : Fin 4 → α) (q : α) :
    ((Finset.univ : Finset (α → β)).filter (fun E => E a0 = L ∧ ∃ j, E (p j) = E q)).card =
      (Fintype.card β) ^ (Fintype.card α - 1) -
        ((Finset.univ.filter (fun E : α → β => E a0 = L ∧ ∀ j, E (p j) ≠ E q)).card) := by
  rw [← card_fixed a0 L]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (α → β)).filter (fun E => E a0 = L))
    (fun E : α → β => ∃ j, E (p j) = E q)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : ((Finset.univ : Finset (α → β)).filter (fun E => E a0 = L ∧ ¬ ∃ j, E (p j) = E q))
      = Finset.univ.filter (fun E => E a0 = L ∧ ∀ j, E (p j) ≠ E q) := by
    ext E; simp
  rw [e1] at h
  omega

end main
end IOM.EqEight

end

section

namespace IOM.EqEight
open IOM

theorem prOne_bind_pure (c : (Block → Block) → Bool) :
    prOne (randFunc.bind fun E => PMF.pure (c E)) =
      ((Finset.univ.filter fun E : Block → Block => c E = true).card : ℝ) / (Fintype.card (Block → Block) : ℝ) := by
  unfold prOne randFunc
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Bool.true_eq]
  rw [← Finset.mul_sum, Finset.sum_boole, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_inv_mul]

end IOM.EqEight

end

section

namespace IOM

theorem randBits_take (n τ : ℕ) :
    (randBits (n + τ)).map (fun Z => Z.take n) = randBits n := by
  unfold randBits
  rw [PMF.map_comp]
  ext b
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  rw [← (Fin.appendEquiv (α := Bool) n τ).sum_comp, Fintype.sum_prod_type]
  have h : ∀ (a : Fin n → Bool) (s : Fin τ → Bool),
      (fun Z : Fin (n+τ) → Bool => List.take n (List.ofFn Z)) (Fin.appendEquiv n τ (a, s)) = List.ofFn a := by
    intro a s
    show List.take n (List.ofFn (Fin.append a s)) = _
    rw [List.ofFn_fin_append]; simp
  simp only [Function.comp_apply, h, PMF.uniformOfFintype_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : b = List.ofFn a
  · simp only [hb, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h2 : ((2:ENNReal)^τ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 : ((2:ENNReal)^τ) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have h4 : ((2:ENNReal)^n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h5 : ((2:ENNReal)^n) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    push_cast
    rw [pow_add, ENNReal.mul_inv (Or.inl h4) (Or.inl h5), ← mul_assoc, mul_comm _ ((2:ENNReal)^n)⁻¹,
      mul_assoc, ENNReal.mul_inv_cancel h2 h3, mul_one]
  · simp [hb]

theorem randOracle_fst (τ : ℕ) (x : Bits × Bits × Bits) :
    (randOracle τ x).map Prod.fst = randBits x.2.2.length := by
  unfold randOracle
  rw [PMF.map_comp]
  exact randBits_take _ _

theorem run_attack (τ : ℕ) :
    attackAdv.run (randOracle τ) =
      (randBits 640).bind fun c₁ => (randBits 128).bind fun c₂ =>
        PMF.pure (decide ((c₁.toChunks 128)[0]? = some c₂ ∨ (c₁.toChunks 128)[1]? = some c₂ ∨
          (c₁.toChunks 128)[2]? = some c₂ ∨ (c₁.toChunks 128)[4]? = some c₂)) := by
  have h1 := randOracle_fst τ (exN₁, [], zeros 640)
  have h2 := randOracle_fst τ (exN₂, [], zeros 128)
  simp only [zeros, List.length_replicate] at h1 h2
  simp only [OracleAdv.run, attackAdv, OracleAdv.runState, PMF.map_bind, PMF.bind_map, PMF.pure_map,
    Function.comp_def, zeros]
  rw [← h1, PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  simp only [Function.comp_apply]
  rw [← h2, PMF.bind_map]; rfl


theorem toChunks_cons (m : ℕ) (x : Bool) (xs : List Bool) :
    List.toChunks (m+1) (x::xs) = List.toChunks.go (m+1) xs #[x] #[] := by
  rw [List.toChunks]; simp

theorem toChunks_go (m : ℕ) : ∀ (xs : List Bool) (a : Array Bool) (b : Array (List Bool)), a.size ≤ m + 1 →
    List.toChunks.go (m+1) xs a b =
      b.toList ++ ((a.toList ++ xs.take (m + 1 - a.size)) :: List.toChunks (m+1) (xs.drop (m + 1 - a.size))) := by
  intro xs
  induction xs with
  | nil => intro a b _; simp [List.toChunks.go, List.toChunks]
  | cons x xs ih =>
    intro a b ha
    rw [List.toChunks.go]
    by_cases h : a.size = m + 1
    · simp only [h, beq_self_eq_true, if_true]
      rw [ih _ _ (by simp)]
      simp [toChunks_cons, ih _ _ (by simp : (#[x] : Array Bool).size ≤ m + 1)]
    · have h' : a.size < m + 1 := by omega
      have : (a.size == m + 1) = false := by simpa using h
      simp only [this]
      rw [ih (a.push x) b (by simp; omega)]
      have e : m + 1 - a.size = (m + 1 - (a.size + 1)) + 1 := by omega
      rw [e]
      simp [List.take_succ_cons, List.drop_succ_cons]

theorem toChunks_step (m : ℕ) (l : List Bool) (hl : l ≠ []) :
    List.toChunks (m+1) l = l.take (m+1) :: List.toChunks (m+1) (l.drop (m+1)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [toChunks_cons, toChunks_go _ _ _ _ (by simp)]
    simp

theorem chunk_get (n : ℕ) (hn : 0 < n) : ∀ (k : ℕ) (l : List Bool), n * k < l.length →
    (l.toChunks n)[k]? = some ((l.drop (n * k)).take n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro k
  induction k with
  | zero =>
    intro l h
    rw [toChunks_step m l (List.ne_nil_of_length_pos (by simpa using h))]
    simp
  | succ k ih =>
    intro l h
    rw [toChunks_step m l (List.ne_nil_of_length_pos (by nlinarith))]
    rw [List.getElem?_cons_succ, ih (l.drop (m+1)) (by
        have e : (m+1)*(k+1) = (m+1)*k + (m+1) := by ring
        rw [List.length_drop]; omega),
      List.drop_drop]
    congr 3
    ring

def blk (A : Fin 640 → Bool) (k : Fin 5) : Fin 128 → Bool := fun j => A ⟨128 * k + j, by omega⟩

theorem chunk_blk (A : Fin 640 → Bool) (k : Fin 5) :
    ((List.ofFn A).toChunks 128)[k.val]? = some (List.ofFn (blk A k)) := by
  have := chunk_get 128 (by norm_num) k.val (List.ofFn A) (by rw [List.length_ofFn]; omega)
  refine this.trans (congrArg some ?_)
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, blk]

def encode : (Fin 640 → Bool) ≃ (Fin 5 → Fin 128 → Bool) where
  toFun := blk
  invFun g := fun i => g ⟨i.val / 128, by omega⟩ ⟨i.val % 128, by omega⟩
  left_inv A := by
    funext i
    simp only [blk]
    congr 1
    ext
    simp only
    omega
  right_inv g := by
    funext k j
    simp only [blk]
    congr 1 <;> ext <;> simp <;> omega

def Cond (g : Fin 5 → Fin 128 → Bool) (B : Fin 128 → Bool) : Prop :=
  g 0 = B ∨ g 1 = B ∨ g 2 = B ∨ g 4 = B

noncomputable instance (g B) : Decidable (Cond g B) := Classical.propDecidable _

theorem card_inner (B : Fin 128 → Bool) :
    (Finset.univ.filter fun g : Fin 5 → Fin 128 → Bool => ¬ Cond g B).card
      = (2^128 - 1)^4 * 2^128 := by
  have : (Finset.univ.filter fun g : Fin 5 → Fin 128 → Bool => ¬ Cond g B) =
      Fintype.piFinset (fun k : Fin 5 => if k = 3 then Finset.univ else Finset.univ.erase B) := by
    ext g
    simp [Cond, Fintype.mem_piFinset, Fin.forall_fin_succ]
  rw [this, Fintype.card_piFinset, Fin.prod_univ_five]
  simp [Finset.card_erase_of_mem]

theorem count_abs {G X : Type} [Fintype G] [Fintype X] (C : G → X → Prop) [∀ g x, Decidable (C g x)]
    (m : ℕ) (h : ∀ x, (Finset.univ.filter fun g => ¬ C g x).card = m) :
    (Finset.univ.filter fun p : G × X => C p.1 p.2).card + Fintype.card X * m
      = Fintype.card G * Fintype.card X := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (G × X))) (fun p => C p.1 p.2)
  have h2 : (Finset.univ.filter fun p : G × X => ¬ C p.1 p.2).card = Fintype.card X * m := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    have : ∀ x : X, (∑ g : G, if ¬ C (g, x).1 (g, x).2 then 1 else 0) = m := fun x => by
      rw [← Finset.card_filter]; exact h x
    simp only [this]
    simp
  rw [← h2, h1, Finset.card_univ, Fintype.card_prod]

theorem card_split :
    (Finset.univ.filter fun x : (Fin 5 → Fin 128 → Bool) × (Fin 128 → Bool) => Cond x.1 x.2).card
      + (2 ^ 128 - 1) ^ 4 * 2 ^ 128 * 2 ^ 128 = (2 ^ 128) ^ 5 * 2 ^ 128 := by
  have := count_abs Cond _ card_inner
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  convert this using 2
  ring

theorem cond_iff (A : Fin 640 → Bool) (B : Fin 128 → Bool) :
    (((List.ofFn A).toChunks 128)[0]? = some (List.ofFn B) ∨ ((List.ofFn A).toChunks 128)[1]? = some (List.ofFn B) ∨
      ((List.ofFn A).toChunks 128)[2]? = some (List.ofFn B) ∨ ((List.ofFn A).toChunks 128)[4]? = some (List.ofFn B))
    ↔ Cond (encode A) B := by
  have h0 := chunk_blk A 0
  have h1 := chunk_blk A 1
  have h2 := chunk_blk A 2
  have h4 := chunk_blk A 4
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  have h4' : ((List.ofFn A).toChunks 128)[4]? = some (List.ofFn (blk A 4)) := h4
  rw [h0, h1, h2, h4']
  simp only [Option.some.injEq, List.ofFn_inj, Cond]
  rfl

theorem randOracle_term (τ : ℕ) :
    prOne (attackAdv.run (randOracle τ)) = 1 - (1 - 1 / 2 ^ 128) ^ 4 := by
  rw [run_attack]
  unfold prOne randBits
  simp only [PMF.bind_map, Function.comp_def]
  have hd : ∀ (P : Prop) [Decidable P], (PMF.pure (decide P)) true = if P then 1 else 0 := by
    intro P _
    rw [PMF.pure_apply]
    by_cases hP : P <;> simp [hP]
  have hd' : ∀ (A : Fin 640 → Bool) (B : Fin 128 → Bool), (PMF.pure (decide
      (((List.ofFn A).toChunks 128)[0]? = some (List.ofFn B) ∨ ((List.ofFn A).toChunks 128)[1]? = some (List.ofFn B) ∨
      ((List.ofFn A).toChunks 128)[2]? = some (List.ofFn B) ∨ ((List.ofFn A).toChunks 128)[4]? = some (List.ofFn B)))) true
      = if Cond (encode A) B then 1 else 0 := by
    intro A B
    rw [hd]
    exact if_congr (cond_iff A B) rfl rfl
  rw [PMF.bind_apply]
  simp only [PMF.bind_apply, tsum_fintype, hd', PMF.uniformOfFintype_apply]
  have e1 : (∑ a : Fin 640 → Bool, ((Fintype.card (Fin 640 → Bool) : ENNReal))⁻¹ *
        ∑ x : Fin 128 → Bool, ((Fintype.card (Fin 128 → Bool) : ENNReal))⁻¹ * if Cond (encode a) x then 1 else 0)
      = ∑ g : Fin 5 → Fin 128 → Bool, ((Fintype.card (Fin 640 → Bool) : ENNReal))⁻¹ *
        ∑ x : Fin 128 → Bool, ((Fintype.card (Fin 128 → Bool) : ENNReal))⁻¹ * if Cond g x then 1 else 0 :=
    Equiv.sum_comp encode (fun g => ((Fintype.card (Fin 640 → Bool) : ENNReal))⁻¹ *
        ∑ x : Fin 128 → Bool, ((Fintype.card (Fin 128 → Bool) : ENNReal))⁻¹ * if Cond g x then 1 else 0)
  rw [e1]
  simp only [← Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun (g : Fin 5 → Fin 128 → Bool) (x : Fin 128 → Bool) =>
    (if Cond g x then (1 : ENNReal) else 0)), Finset.sum_boole]
  have hsum := card_split
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h640n : (2:ℕ) ^ 640 = (2 ^ 128) ^ 5 := by rw [← pow_mul]
  have hT1 : 1 ≤ (2:ℕ) ^ 128 := Nat.one_le_two_pow
  rw [h640n]
  generalize hTd : (2:ℕ) ^ 128 = T at hsum hT1 ⊢
  have hTr : (2:ℝ) ^ 128 = T := by rw [← hTd]; norm_cast
  have hr : ((Finset.univ.filter fun x : (Fin 5 → Fin 128 → Bool) × (Fin 128 → Bool) => Cond x.1 x.2).card : ℝ)
      = (T : ℝ) ^ 5 * T - ((T : ℝ) - 1) ^ 4 * T * T := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hsum
    push_cast [Nat.cast_sub hT1] at this
    linarith
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hr, hTr]
  push_cast
  field_simp

end IOM

end

section

namespace IOM.EqEight
open IOM

theorem toBits_length' (x : Block) : (Block.toBits x).length = 128 := by
  unfold Block.toBits; exact List.length_ofFn

theorem toBits_inj {x y : Block} (h : Block.toBits x = Block.toBits y) : x = y := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have := congrArg (fun l => l[i]?) h
  simp only [Block.toBits, List.getElem?_ofFn] at this
  simpa [hi] using this

theorem run_gcm (τ : ℕ) (E : Block → Block) :
    attackAdv.run (gcmOracle τ E) = PMF.pure (decide (
      ((gcmEnc τ E exN₁ [] (zeros 640)).1.toChunks 128)[0]? = some (gcmEnc τ E exN₂ [] (zeros 128)).1 ∨
      ((gcmEnc τ E exN₁ [] (zeros 640)).1.toChunks 128)[1]? = some (gcmEnc τ E exN₂ [] (zeros 128)).1 ∨
      ((gcmEnc τ E exN₁ [] (zeros 640)).1.toChunks 128)[2]? = some (gcmEnc τ E exN₂ [] (zeros 128)).1 ∨
      ((gcmEnc τ E exN₁ [] (zeros 640)).1.toChunks 128)[4]? = some (gcmEnc τ E exN₂ [] (zeros 128)).1)) := by
  simp [OracleAdv.run, attackAdv, OracleAdv.runState, gcmOracle, PMF.pure_bind, PMF.pure_map]

theorem xorBits_zeros (n : ℕ) (S : Bits) (h : S.length = n) : xorBits (zeros n) S = S := by
  subst h
  unfold xorBits zeros
  induction S with
  | nil => simp
  | cons b l ih => simp [List.replicate_succ, ih]

theorem len1 : exN₁.length ≠ 96 := by simp [exN₁, zeros]
theorem len2 : exN₂.length ≠ 96 := by simp [exN₂, zeros]

theorem enc1 (τ : ℕ) (E : Block → Block) :
    (gcmEnc τ E exN₁ [] (zeros 640)).1 =
      (Block.toBits (E (inc^[1] (ghash (E 0) [] exN₁))) ++ Block.toBits (E (inc^[2] (ghash (E 0) [] exN₁))) ++
       Block.toBits (E (inc^[3] (ghash (E 0) [] exN₁))) ++ Block.toBits (E (inc^[4] (ghash (E 0) [] exN₁))) ++
       Block.toBits (E (inc^[5] (ghash (E 0) [] exN₁)))) := by
  have hb : blockLen 128 (zeros 640) = 5 := by
    unfold blockLen; rw [show (zeros 640).length = 640 by simp only [zeros, List.length_replicate]]
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  simp only [gcmEnc, initCounter, if_neg len1, hb, ctr]
  simp [List.range_succ, List.flatten, toBits_length']
  have hz : (zeros 640).length = 640 := by simp only [zeros, List.length_replicate]
  have hS : ((E (inc (ghash (E 0#128) [] exN₁))).toBits ++
        ((E (inc (inc (ghash (E 0#128) [] exN₁)))).toBits ++
        ((E (inc (inc (inc (ghash (E 0#128) [] exN₁))))).toBits ++
        ((E (inc (inc (inc (inc (ghash (E 0#128) [] exN₁)))))).toBits ++
        (E (inc (inc (inc (inc (inc (ghash (E 0#128) [] exN₁))))))).toBits)))).length = 640 := by
    simp [toBits_length']
  rw [hz]
  simp only [msb, List.take_of_length_le (le_of_eq hS)]
  rw [xorBits_zeros _ _ hS]

theorem enc2 (τ : ℕ) (E : Block → Block) :
    (gcmEnc τ E exN₂ [] (zeros 128)).1 = Block.toBits (E (inc^[1] (ghash (E 0) [] exN₂))) := by
  have hb : blockLen 128 (zeros 128) = 1 := by
    unfold blockLen; rw [show (zeros 128).length = 128 by simp only [zeros, List.length_replicate]]
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hz : (zeros 128).length = 128 := by simp only [zeros, List.length_replicate]
  simp only [gcmEnc, initCounter, if_neg len2, hb, ctr]
  simp [List.range_succ, List.flatten]
  rw [hz]
  simp only [msb, List.take_of_length_le (le_of_eq (toBits_length' _))]
  rw [xorBits_zeros _ _ (toBits_length' _)]

theorem chunks5 (a b c d e : Bits) (ha : a.length = 128) (hb : b.length = 128) (hc : c.length = 128)
    (hd : d.length = 128) (he : e.length = 128) :
    ((a ++ b ++ c ++ d ++ e).toChunks 128)[0]? = some a ∧ ((a ++ b ++ c ++ d ++ e).toChunks 128)[1]? = some b ∧
    ((a ++ b ++ c ++ d ++ e).toChunks 128)[2]? = some c ∧ ((a ++ b ++ c ++ d ++ e).toChunks 128)[4]? = some e := by
  have hl : (a ++ b ++ c ++ d ++ e).length = 640 := by simp [ha, hb, hc, hd, he]
  have g := fun k (hk : 128 * k < 640) => chunk_get 128 (by norm_num) k (a ++ b ++ c ++ d ++ e) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g 0 (by norm_num)]; simp [List.append_assoc, ha]
  · rw [g 1 (by norm_num)]; simp [List.drop_append, ha, hb, hc, hd, he, List.take_append]
  · rw [g 2 (by norm_num)]; simp [List.drop_append, ha, hb, hc, hd, he, List.take_append]
  · rw [g 4 (by norm_num)]
    have h1 : a.drop 512 = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : b.drop 384 = [] := List.drop_eq_nil_of_le (by omega)
    have h3 : c.drop 256 = [] := List.drop_eq_nil_of_le (by omega)
    simp [List.drop_append, ha, hb, hc, hd, he, List.take_append, h1, h2, h3]

end IOM.EqEight

end

section

namespace IOM.EqEight
open IOM IOM.Counts

noncomputable def Pt (L : Block) (j : Fin 4) : Block := inc^[![1, 2, 3, 5] j] (ghash L [] exN₁)
noncomputable def Qt (L : Block) : Block := inc (ghash L [] exN₂)

theorem cond_iff (τ : ℕ) (E : Block → Block) :
    (((gcmEnc τ E exN₁ [] (zeros 640)).1.toChunks 128)[0]? = some (gcmEnc τ E exN₂ [] (zeros 128)).1 ∨
      ((gcmEnc τ E exN₁ [] (zeros 640)).1.toChunks 128)[1]? = some (gcmEnc τ E exN₂ [] (zeros 128)).1 ∨
      ((gcmEnc τ E exN₁ [] (zeros 640)).1.toChunks 128)[2]? = some (gcmEnc τ E exN₂ [] (zeros 128)).1 ∨
      ((gcmEnc τ E exN₁ [] (zeros 640)).1.toChunks 128)[4]? = some (gcmEnc τ E exN₂ [] (zeros 128)).1) ↔
    ∃ j, E (Pt (E 0) j) = E (Qt (E 0)) := by
  rw [enc1, enc2]
  obtain ⟨h0, h1, h2, h4⟩ := chunks5 (Block.toBits (E (inc^[1] (ghash (E 0) [] exN₁))))
    (Block.toBits (E (inc^[2] (ghash (E 0) [] exN₁)))) (Block.toBits (E (inc^[3] (ghash (E 0) [] exN₁))))
    (Block.toBits (E (inc^[4] (ghash (E 0) [] exN₁)))) (Block.toBits (E (inc^[5] (ghash (E 0) [] exN₁))))
    (toBits_length' _) (toBits_length' _) (toBits_length' _) (toBits_length' _) (toBits_length' _)
  rw [h0, h1, h2, h4]
  simp only [Option.some.injEq]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, by simpa [Pt, Qt] using congrArg (fun b => b) (toBits_inj h)⟩
    · exact ⟨1, by simpa [Pt, Qt] using toBits_inj h⟩
    · exact ⟨2, by simpa [Pt, Qt] using toBits_inj h⟩
    · exact ⟨3, by simpa [Pt, Qt] using toBits_inj h⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · left; simp only [Pt, Qt] at hj; simpa using congrArg Block.toBits hj
    · right; left; simp only [Pt, Qt] at hj; simpa using congrArg Block.toBits hj
    · right; right; left; simp only [Pt, Qt] at hj; simpa using congrArg Block.toBits hj
    · right; right; right; simp only [Pt, Qt] at hj; simpa using congrArg Block.toBits hj

end IOM.EqEight

end

section

namespace IOM.EqEight
open IOM IOM.Counts

theorem coll0 (L : Block) : Coll L 0 exN₁ exN₂ ↔ L = 0 := by
  rw [coll_iff]
  constructor
  · intro h
    unfold Eqr at h
    simp only [Function.iterate_zero, id_eq] at h
    rw [Z_xor_W] at h
    have h0 : gmulC cB (gmulC 0 0) = 0 := by decide +kernel
    exact cB_unique (h.trans h0.symm)
  · rintro rfl; unfold Eqr; decide +kernel

noncomputable def BS : Finset Block := insert 0 (tL1.toFinset ∪ tL2.toFinset ∪ tL4.toFinset)

theorem BS_card : BS.card = 94 := by unfold BS; decide +kernel

theorem BS_iff (L : Block) : L ∈ BS ↔ (Coll L 0 exN₁ exN₂ ∨ Coll L 1 exN₁ exN₂ ∨ Coll L 2 exN₁ exN₂ ∨
    Coll L 4 exN₁ exN₂) := by
  unfold BS
  rw [coll0]
  simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, coll_iff, sol1, sol2, sol4]
  tauto

theorem inc_inj : Function.Injective inc := by
  intro x y h
  have h1 := inc_toNat x
  have h2 := inc_toNat y
  have hx := x.isLt
  have hy := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [h] at h1
  have : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  rw [this] at h1 h2
  omega

theorem Pt_inj (L : Block) : Function.Injective (Pt L) := by
  intro a b h
  by_contra hne
  have key : ∀ x y : Fin 4, x < y → Pt L x = Pt L y → False := by
    intro x y hxy hh
    have := congrArg BitVec.toNat hh
    simp only [Pt, incIter_toNat] at this
    have h2 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [h2] at this
    fin_cases x <;> fin_cases y <;> simp at hxy <;> simp at this <;> omega
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact key a b h' h
  · exact key b a h' h.symm

theorem xor_zero_iff' (a b : Block) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = (a ^^^ b) ^^^ b := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      _ = 0 ^^^ b := by rw [h]
      _ = b := BitVec.zero_xor
  · intro h; rw [h, BitVec.xor_self]; rfl

theorem iter_succ_inj (k : ℕ) (x y : Block) (h : inc^[k + 1] x = inc y) : inc^[k] x = y := by
  rw [Function.iterate_succ_apply'] at h
  exact inc_inj h

theorem Pt_eq_Qt_iff (L : Block) : (∃ j, Pt L j = Qt L) ↔ L ∈ BS := by
  rw [BS_iff]
  unfold Coll
  simp only [xor_zero_iff']
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · left; exact iter_succ_inj 0 _ _ hj
    · right; left; exact iter_succ_inj 1 _ _ hj
    · right; right; left; exact iter_succ_inj 2 _ _ hj
    · right; right; right; exact iter_succ_inj 4 _ _ hj
  · rintro (h | h | h | h)
    · exact ⟨0, by simp only [Pt, Qt]; rw [← h]; rfl⟩
    · exact ⟨1, by simp only [Pt, Qt]; rw [← h]; rfl⟩
    · exact ⟨2, by simp only [Pt, Qt]; rw [← h]; rfl⟩
    · exact ⟨3, by simp only [Pt, Qt]; rw [← h]; rfl⟩

end IOM.EqEight

end

section

namespace IOM.EqEight
open IOM IOM.Counts

theorem cardBlock : Fintype.card Block = 2^128 := by
  have := Fintype.card_congr (BitVec.equivFin : BitVec 128 ≃+* Fin (2^128)).toEquiv
  rw [Fintype.card_fin] at this
  exact this

open Classical in
theorem termA (τ : ℕ) : prOne (randFunc.bind fun E => attackAdv.run (gcmOracle τ E)) =
    ((Finset.univ.filter fun E : Block → Block => ∃ j, E (Pt (E 0) j) = E (Qt (E 0))).card : ℝ) /
      (Fintype.card (Block → Block) : ℝ) := by
  have h : (fun E : Block → Block => attackAdv.run (gcmOracle τ E)) =
      fun E => PMF.pure (decide (∃ j, E (Pt (E 0) j) = E (Qt (E 0)))) := by
    funext E
    rw [run_gcm]
    exact congrArg PMF.pure (decide_eq_decide.2 (cond_iff τ E))
  rw [h, prOne_bind_pure]
  simp only [decide_eq_true_eq]

open Classical in
theorem card_fiber_gen {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (a0 : α) (R : β → (α → β) → Prop) :
    (Finset.univ.filter fun E : α → β => R (E a0) E).card =
    ∑ L : β, (Finset.univ.filter fun E : α → β => E a0 = L ∧ R L E).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun E : α → β => E a0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro L _
  apply congrArg Finset.card
  ext E
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h0⟩; subst h0; exact ⟨rfl, h1⟩
  · rintro ⟨h0, h1⟩; subst h0; exact ⟨h1, rfl⟩

open Classical in
theorem total_gen {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (a0 : α)
    (P : β → Fin 4 → α) (Q : β → α) (BSf : Finset β) (hBS : ∀ L, L ∈ BSf ↔ ∃ j, P L j = Q L)
    (hinj : ∀ L, Function.Injective (P L)) (hcard : Fintype.card α = Fintype.card β)
    (hb : 100 ≤ Fintype.card β) :
    ((Finset.univ.filter fun E : α → β => ∃ j, E (P (E a0) j) = E (Q (E a0))).card : ℝ) /
        (Fintype.card (α → β) : ℝ) =
      (BSf.card : ℝ) / (Fintype.card β : ℝ) +
        ((Fintype.card β : ℝ) - BSf.card) / (Fintype.card β : ℝ) *
          (1 - (((Fintype.card β : ℝ) - 1) / (Fintype.card β : ℝ)) ^ 4) := by
  have hfib : (Finset.univ.filter fun E : α → β => ∃ j, E (P (E a0) j) = E (Q (E a0))).card =
      ∑ L : β, (Finset.univ.filter fun E : α → β => E a0 = L ∧ ∃ j, E (P L j) = E (Q L)).card :=
    by convert card_fiber_gen a0 (fun L E => ∃ j, E (P L j) = E (Q L))
  rw [hfib]
  have hmem : ∀ L ∈ BSf, ((Finset.univ.filter fun E : α → β => E a0 = L ∧ ∃ j, E (P L j) = E (Q L)).card : ℝ) =
      (Fintype.card β : ℝ) ^ (Fintype.card β - 1) := by
    intro L hL
    obtain ⟨j, hj⟩ := (hBS L).1 hL
    have h := card_coll (β := β) (α := α) a0 L (P L) (Q L)
    have h0 : (Finset.univ.filter fun E : α → β => E a0 = L ∧ ∀ j, E (P L j) ≠ E (Q L)) = ∅ := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_forall,
        not_not]
      intro _; exact ⟨j, by rw [hj]⟩
    rw [h0, Finset.card_empty, Nat.sub_zero, hcard] at h
    rw [h]; push_cast; rfl
  have hnot : ∀ L, L ∉ BSf → ((Finset.univ.filter fun E : α → β => E a0 = L ∧ ∃ j, E (P L j) = E (Q L)).card : ℝ) =
      (Fintype.card β : ℝ) ^ (Fintype.card β - 1) -
        ((Fintype.card β : ℝ) - 1) ^ 4 * (Fintype.card β : ℝ) ^ (Fintype.card β - 1) /
          (Fintype.card β : ℝ) ^ 4 := by
    intro L hL
    have hne : ∀ j, P L j ≠ Q L := fun j hj => hL ((hBS L).2 ⟨j, hj⟩)
    have h1 := card_noncoll (β := β) (α := α) a0 L (P L) (hinj L) (Q L) hne
    have h2 := card_coll (β := β) (α := α) a0 L (P L) (Q L)
    rw [hcard] at h1 h2
    generalize (Finset.univ.filter fun E : α → β => E a0 = L ∧ ∃ j, E (P L j) = E (Q L)).card = c at h2 ⊢
    generalize (Finset.univ.filter fun E : α → β => E a0 = L ∧ ∀ j, E (P L j) ≠ E (Q L)).card = d at h1 h2
    generalize Fintype.card β = n at h1 h2 hb ⊢
    have hle : d ≤ n ^ (n - 1) := by
      have h3 : d * n ^ 4 ≤ n ^ (n - 1) * n ^ 4 := by
        rw [h1, mul_comm (n ^ (n - 1))]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le n 1) 4)
      exact Nat.le_of_mul_le_mul_right h3 (by positivity)
    rw [h2, Nat.cast_sub hle]
    have hn : (n : ℝ) ≠ 0 := by positivity
    have h1' : (d : ℝ) * (n : ℝ) ^ 4 = ((n : ℝ) - 1) ^ 4 * (n : ℝ) ^ (n - 1) := by
      have := congrArg (Nat.cast : ℕ → ℝ) h1
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
      exact this
    have hd : (d : ℝ) = ((n : ℝ) - 1) ^ 4 * (n : ℝ) ^ (n - 1) / (n : ℝ) ^ 4 := by
      rw [eq_div_iff (by positivity)]; exact h1'
    rw [hd]; push_cast; rfl
  rw [Nat.cast_sum]
  have hsum : ∑ L : β, ((Finset.univ.filter fun E : α → β => E a0 = L ∧ ∃ j, E (P L j) = E (Q L)).card : ℝ) =
      ∑ L : β, if L ∈ BSf then (Fintype.card β : ℝ) ^ (Fintype.card β - 1) else
        ((Fintype.card β : ℝ) ^ (Fintype.card β - 1) -
        ((Fintype.card β : ℝ) - 1) ^ 4 * (Fintype.card β : ℝ) ^ (Fintype.card β - 1) /
          (Fintype.card β : ℝ) ^ 4) := by
    apply Finset.sum_congr rfl
    intro L _
    split_ifs with h
    · exact hmem L h
    · exact hnot L h
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fun, hcard]
  have hle := Finset.card_le_univ BSf
  generalize Fintype.card β = n at hb hle ⊢
  have hnat : n ^ n = n * n ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hX : (n : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [Nat.cast_sub hle, hnat]
  push_cast
  field_simp

theorem eq_8_main (τ : ℕ) (_hτ : 64 ≤ τ ∧ τ ≤ 128) :
    advPriv τ randFunc attackAdv = 94 * (1 - 1 / 2 ^ 128) ^ 4 / 2 ^ 128 := by
  unfold advPriv
  rw [termA τ, randOracle_term τ]
  have hb : 100 ≤ Fintype.card Block := by rw [cardBlock]; norm_num
  have h := total_gen (α := Block) (β := Block) 0 Pt Qt BS (fun L => (Pt_eq_Qt_iff L).symm) Pt_inj rfl hb
  rw [h, BS_card, cardBlock]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hn : (2 : ℝ) ^ 128 ≠ 0 := by positivity
  generalize (2 : ℝ) ^ 128 = n at hn ⊢
  field_simp
  ring

theorem printed_false (h : (94 : ℝ) / 2 ^ 128 ≤ 94 * (1 - 1 / 2 ^ 128) ^ 4 / 2 ^ 128) : False := by
  have hx : (2 : ℝ) ≤ 2 ^ 128 := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 128 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ 128 = x at hx h
  have hxp : 0 < x := by linarith
  have h1 : 0 < 1 / x := by positivity
  have h2 : 1 / x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hxp (by norm_num)]; linarith
  have h3 : (1 - 1 / x) ^ 4 < 1 := by
    have : 0 ≤ 1 - 1 / x := by linarith
    have : 1 - 1 / x < 1 := by linarith
    exact pow_lt_one₀ (by linarith) this (by norm_num)
  rw [div_le_div_iff_of_pos_right hxp] at h
  linarith

end IOM.EqEight

end

open IOM

theorem solution : ¬ (∀ (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128),
    (94 : ℝ) / 2 ^ 128 ≤ advPriv τ randFunc attackAdv) := by
  intro h
  have h1 := h 64 ⟨le_refl _, by norm_num⟩
  rw [IOM.EqEight.eq_8_main 64 ⟨le_refl _, by norm_num⟩] at h1
  exact IOM.EqEight.printed_false h1
