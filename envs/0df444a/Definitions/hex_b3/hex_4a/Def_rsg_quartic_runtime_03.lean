-- Prove2me | Definitions.hex_b3.hex_4a.Def_rsg_quartic_runtime_03
-- name    : rsg_quartic_runtime_03
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-30T17:19:35.484302+00:00
-- url     : https://prove2.me/theorems/b34a1a90-41a2-5c7b-86b8-516bf137362d
-- title:
--   Polynomial basis for binary extension fields
-- statement:
--   Defines binary polynomial operations and the extension-field and basis data used to relate the typed construction to its executable coordinate model.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_45.hex_06.Def_rsg_quartic_runtime_02
import Mathlib

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticBinaryField

/-! The word algorithms and quotient arithmetic are adapted from
`GapCVP.Core.EffectiveBinaryField` and `GapCVP.BinaryFieldInverseAlgebra`. -/

open scoped BigOperators
open Polynomial
abbrev Word (e : ℕ) := Fin e → Bool
def allWords : (e : ℕ) → List (Word e)
  | 0 => [fun i => Fin.elim0 i]
  | e + 1 =>
      (allWords e).flatMap fun tail =>
        [Fin.cases false tail, Fin.cases true tail]
theorem word_head_tail {e : ℕ} (word : Word (e + 1)) :
    Fin.cases (word 0) (fun i : Fin e => word i.succ) = word := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl
theorem mem_allWords {e : ℕ} (word : Word e) : word ∈ allWords e := by
  induction e with
  | zero =>
      have heq : word = (fun i : Fin 0 => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      simp [allWords, heq]
  | succ e ih =>
      let tail : Word e := fun i => word i.succ
      have htail : tail ∈ allWords e := ih tail
      have hword : Fin.cases (word 0) tail = word :=
        word_head_tail word
      rw [← hword, allWords]
      apply List.mem_flatMap.mpr
      refine ⟨tail, htail, ?_⟩
      cases hbit : word 0 <;> simp
def bitValue (bit : Bool) : ZMod 2 :=
  if bit then 1 else 0
theorem bitValue_xor (left right : Bool) :
    bitValue (Bool.xor left right) =
      bitValue left + bitValue right := by
  cases left <;> cases right <;> decide
theorem bitValue_and (left right : Bool) :
    bitValue (left && right) =
      bitValue left * bitValue right := by
  cases left <;> cases right <;> decide
theorem bitValue_decide (value : ZMod 2) :
    bitValue (decide (value = 1)) = value := by
  by_cases h : value = 1
  · subst value
    decide
  · have hz : value = 0 := (by decide : ∀ x : ZMod 2, x = 1 ∨ x = 0) value |>.resolve_left h
    simp [bitValue, hz]
noncomputable def wordPolynomial {e : ℕ}
    (word : Word e) : (ZMod 2)[X] :=
  ∑ i : Fin e, Polynomial.monomial i.val (bitValue (word i))
@[simp] theorem wordPolynomial_coeff_fin {e : ℕ}
    (word : Word e) (i : Fin e) :
    (wordPolynomial word).coeff i.val = bitValue (word i) := by
  classical
  unfold wordPolynomial
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hval : j.val ≠ i.val := by
      intro heq
      exact hji (Fin.ext heq)
    simp [Polynomial.coeff_monomial, hval]
  · simp
theorem wordPolynomial_coeff_eq_zero {e : ℕ}
    (word : Word e) (k : ℕ) (hk : e ≤ k) :
    (wordPolynomial word).coeff k = 0 := by
  classical
  simp [wordPolynomial, Polynomial.coeff_monomial,
    show ∀ i : Fin e, i.val ≠ k by
      intro i h
      have := i.isLt
      omega]
theorem wordPolynomial_degree_lt {e : ℕ}
    (word : Word e) :
    (wordPolynomial word).degree < (e : WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ e).mpr
  intro k hk
  exact wordPolynomial_coeff_eq_zero word k hk
noncomputable def monicPolynomial {e : ℕ}
    (word : Word e) : (ZMod 2)[X] :=
  Polynomial.X ^ e + wordPolynomial word
noncomputable def coefficientWord (e : ℕ) (p : (ZMod 2)[X]) : Word e :=
  fun i => decide (p.coeff i.val = 1)
theorem wordPolynomial_coefficientWord
    (e : ℕ) (p : (ZMod 2)[X])
    (hdegree : p.degree < (e : WithBot ℕ)) :
    wordPolynomial (coefficientWord e p) = p := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < e
  · let i : Fin e := ⟨k, hk⟩
    change
      (wordPolynomial (coefficientWord e p)).coeff i.val =
        p.coeff i.val
    rw [wordPolynomial_coeff_fin]
    exact bitValue_decide (p.coeff i.val)
  · have hke : e ≤ k := Nat.le_of_not_gt hk
    rw [wordPolynomial_coeff_eq_zero _ k hke]
    symm
    exact ((Polynomial.degree_lt_iff_coeff_zero p e).mp hdegree) k hke
theorem exists_monicPolynomial_word
    {e : ℕ} (p : (ZMod 2)[X])
    (hmonic : p.Monic) (hdegree : p.natDegree = e) :
    ∃ word : Word e, monicPolynomial word = p := by
  let lower := p.eraseLead
  have hlow : lower.degree < (e : WithBot ℕ) := by
    have hp : p ≠ 0 := hmonic.ne_zero
    have h := Polynomial.degree_eraseLead_lt hp
    rw [Polynomial.degree_eq_natDegree hp, hdegree] at h
    exact h
  refine ⟨coefficientWord e lower, ?_⟩
  unfold monicPolynomial
  rw [wordPolynomial_coefficientWord e lower hlow]
  have hlead := Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff p
  rw [hdegree, hmonic.leadingCoeff, ← Polynomial.X_pow_eq_monomial] at hlead
  simpa [add_comm] using hlead
theorem exists_monic_irreducible_polynomial
    (e : ℕ) (he : 0 < e) :
    ∃ p : (ZMod 2)[X],
      p.Monic ∧ p.natDegree = e ∧ Irreducible p := by
  obtain ⟨root, hroot⟩ :=
    Field.exists_primitive_element_of_finite_top
      (ZMod 2) (GaloisField 2 e)
  have hintegral : IsIntegral (ZMod 2) root :=
    IsIntegral.of_finite (ZMod 2) root
  refine ⟨minpoly (ZMod 2) root,
    minpoly.monic hintegral, ?_, minpoly.irreducible hintegral⟩
  calc
    (minpoly (ZMod 2) root).natDegree =
        Module.finrank (ZMod 2) (GaloisField 2 e) :=
      (Field.primitive_element_iff_minpoly_natDegree_eq
        (ZMod 2) root).mp hroot
    _ = e := GaloisField.finrank 2 (Nat.ne_of_gt he)
theorem exists_monic_irreducible_word
    (e : ℕ) (he : 0 < e) :
    ∃ word : Word e, Irreducible (monicPolynomial word) := by
  obtain ⟨p, hmonic, hdegree, hirr⟩ :=
    exists_monic_irreducible_polynomial e he
  obtain ⟨word, hword⟩ :=
    exists_monicPolynomial_word p hmonic hdegree
  exact ⟨word, hword.symm ▸ hirr⟩
theorem monicPolynomial_monic {e : ℕ}
    (word : Word e) :
    (monicPolynomial word).Monic := by
  exact Polynomial.monic_X_pow_add (wordPolynomial_degree_lt word)
theorem monicPolynomial_natDegree {e : ℕ}
    (word : Word e) :
    (monicPolynomial word).natDegree = e := by
  have hdegree :
      (monicPolynomial word).degree = (e : WithBot ℕ) := by
    unfold monicPolynomial
    have hlt :
        (wordPolynomial word).degree <
          (Polynomial.X ^ e : (ZMod 2)[X]).degree := by
      simpa using wordPolynomial_degree_lt word
    simpa using Polynomial.degree_add_eq_left_of_degree_lt hlt
  have hne : monicPolynomial word ≠ 0 :=
    (monicPolynomial_monic word).ne_zero
  rw [Polynomial.degree_eq_natDegree hne] at hdegree
  exact_mod_cast hdegree
theorem bitValue_foldl {α : Type}
    (items : List α) (step : Bool → α → Bool)
    (weight : α → ZMod 2)
    (hstep : ∀ accumulator item,
      bitValue (step accumulator item) =
        bitValue accumulator + weight item)
    (initial : Bool) :
    bitValue (items.foldl step initial) =
      bitValue initial + (items.map weight).sum := by
  induction items generalizing initial with
  | nil => simp only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
  | cons item rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (step initial item), hstep]
      ac_rfl
theorem finRange_list_sum {e : ℕ} (f : Fin e → ZMod 2) :
    ((List.finRange e).map f).sum = ∑ i : Fin e, f i := by
  rfl
def multiplyWords {e : ℕ} (left right : Word e) : Word (2 * e) :=
  fun k =>
    (List.finRange e).foldl
      (fun acc i =>
        (List.finRange e).foldl
          (fun inner j =>
            if i.val + j.val = k.val then
              Bool.xor inner (left i && right j)
            else inner)
          acc)
      false
theorem bitValue_multiplyWords {e : ℕ}
    (left right : Word e) (k : Fin (2 * e)) :
    bitValue (multiplyWords left right k) =
      ∑ i : Fin e, ∑ j : Fin e,
        if i.val + j.val = k.val then
          bitValue (left i) * bitValue (right j)
        else 0 := by
  have hinner (i : Fin e) (initial : Bool) :
      bitValue
        ((List.finRange e).foldl
          (fun inner j =>
            if i.val + j.val = k.val then
              Bool.xor inner (left i && right j)
            else inner)
          initial) =
        bitValue initial +
          ∑ j : Fin e,
            if i.val + j.val = k.val then
              bitValue (left i) * bitValue (right j)
            else 0 := by
    calc
      bitValue
        ((List.finRange e).foldl
          (fun inner j =>
            if i.val + j.val = k.val then
              Bool.xor inner (left i && right j)
            else inner)
          initial) =
        bitValue initial +
          ((List.finRange e).map fun j =>
            if i.val + j.val = k.val then
              bitValue (left i) * bitValue (right j)
            else 0).sum := by
          apply bitValue_foldl
          intro accumulator j
          by_cases hij : i.val + j.val = k.val
          · simp [hij, bitValue_xor, bitValue_and]
          · simp [hij]
      _ = bitValue initial +
          ∑ j : Fin e,
            if i.val + j.val = k.val then
              bitValue (left i) * bitValue (right j)
            else 0 := by
          rw [finRange_list_sum]
  unfold multiplyWords
  calc
    bitValue
      ((List.finRange e).foldl
        (fun acc i =>
          (List.finRange e).foldl
            (fun inner j =>
              if i.val + j.val = k.val then
                Bool.xor inner (left i && right j)
              else inner)
            acc)
        false) =
      bitValue false +
        ((List.finRange e).map fun i =>
          ∑ j : Fin e,
            if i.val + j.val = k.val then
              bitValue (left i) * bitValue (right j)
            else 0).sum := by
        apply bitValue_foldl
        intro accumulator i
        exact hinner i accumulator
    _ = ∑ i : Fin e, ∑ j : Fin e,
          if i.val + j.val = k.val then
            bitValue (left i) * bitValue (right j)
          else 0 := by
        rw [finRange_list_sum]
        simp [bitValue]
theorem wordPolynomial_mul_coeff {e : ℕ}
    (left right : Word e) (k : ℕ) :
    (wordPolynomial left * wordPolynomial right).coeff k =
      ∑ i : Fin e, ∑ j : Fin e,
        if i.val + j.val = k then
          bitValue (left i) * bitValue (right j)
        else 0 := by
  classical
  simp [wordPolynomial, Finset.sum_mul, Finset.mul_sum,
    Polynomial.finsetSum_coeff, Polynomial.monomial_mul_monomial,
    Polynomial.coeff_monomial]
  rw [Finset.sum_comm]
theorem wordPolynomial_multiplyWords {e : ℕ}
    (left right : Word e) :
    wordPolynomial (multiplyWords left right) =
      wordPolynomial left * wordPolynomial right := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < 2 * e
  · let i : Fin (2 * e) := ⟨k, hk⟩
    change
      (wordPolynomial (multiplyWords left right)).coeff i.val =
        (wordPolynomial left * wordPolynomial right).coeff i.val
    rw [wordPolynomial_coeff_fin, bitValue_multiplyWords,
      wordPolynomial_mul_coeff]
  · have hlarge : 2 * e ≤ k := Nat.le_of_not_gt hk
    rw [wordPolynomial_coeff_eq_zero _ k hlarge,
      wordPolynomial_mul_coeff]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hne : i.val + j.val ≠ k := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    simp [hne]
def monicWord {e : ℕ} (lower : Word e) : Word (2 * e) :=
  fun i =>
    if h : i.val < e then lower ⟨i.val, h⟩
    else decide (i.val = e)
theorem bitValue_injective : Function.Injective bitValue := by
  intro left right h
  cases left <;> cases right <;> simp [bitValue] at h ⊢
theorem wordPolynomial_injective {e : ℕ} :
    Function.Injective (@wordPolynomial e) := by
  intro left right h
  funext i
  apply bitValue_injective
  have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) h
  simpa using hcoeff
theorem wordPolynomial_monicWord {e : ℕ} (he : 0 < e)
    (lower : Word e) :
    wordPolynomial (monicWord lower) = monicPolynomial lower := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < 2 * e
  · let i : Fin (2 * e) := ⟨k, hk⟩
    change
      (wordPolynomial (monicWord lower)).coeff i.val =
        (monicPolynomial lower).coeff i.val
    rw [wordPolynomial_coeff_fin]
    unfold monicPolynomial
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    by_cases hlow : i.val < e
    · have hne : i.val ≠ e := Nat.ne_of_lt hlow
      rw [if_neg hne]
      simp only [zero_add]
      change
        bitValue (if h : i.val < e then lower ⟨i.val, h⟩
          else decide (i.val = e)) =
          (wordPolynomial lower).coeff i.val
      simp only [hlow, ↓reduceDIte]
      exact (wordPolynomial_coeff_fin lower ⟨i.val, hlow⟩).symm
    · have hlarge : e ≤ i.val := Nat.le_of_not_gt hlow
      rw [wordPolynomial_coeff_eq_zero lower i.val hlarge, add_zero]
      change
        bitValue (if h : i.val < e then lower ⟨i.val, h⟩
          else decide (i.val = e)) =
          if i.val = e then 1 else 0
      simp [hlow, bitValue]
  · have hlarge : 2 * e ≤ k := Nat.le_of_not_gt hk
    rw [wordPolynomial_coeff_eq_zero _ k hlarge]
    unfold monicPolynomial
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hke : e ≤ k := by omega
    rw [wordPolynomial_coeff_eq_zero lower k hke]
    have hne : k ≠ e := by omega
    simp [hne]
theorem multiplyWords_eq_monicWord_iff {e : ℕ} (he : 0 < e)
    (left right lower : Word e) :
    multiplyWords left right = monicWord lower ↔
      wordPolynomial left * wordPolynomial right =
        monicPolynomial lower := by
  constructor
  · intro h
    calc
      wordPolynomial left * wordPolynomial right =
          wordPolynomial (multiplyWords left right) :=
        (wordPolynomial_multiplyWords left right).symm
      _ = wordPolynomial (monicWord lower) := congrArg wordPolynomial h
      _ = monicPolynomial lower := wordPolynomial_monicWord he lower
  · intro h
    apply wordPolynomial_injective
    rw [wordPolynomial_multiplyWords,
      wordPolynomial_monicWord he lower]
    exact h
def noProperFactors (e : ℕ) (lower : Word e) : Bool :=
  (allWords e).all fun left =>
    (allWords e).all fun right =>
      decide (multiplyWords left right ≠ monicWord lower)
theorem noProperFactors_eq_true_iff {e : ℕ} (lower : Word e) :
    noProperFactors e lower = true ↔
      ∀ left right : Word e,
        multiplyWords left right ≠ monicWord lower := by
  constructor
  · intro h left right
    have hleft := (List.all_eq_true.mp h) left (mem_allWords left)
    have hright := (List.all_eq_true.mp hleft) right (mem_allWords right)
    exact of_decide_eq_true hright
  · intro h
    apply List.all_eq_true.mpr
    intro left _
    apply List.all_eq_true.mpr
    intro right _
    exact decide_eq_true (h left right)
theorem monicPolynomial_irreducible_iff {e : ℕ} (he : 0 < e)
    (lower : Word e) :
    Irreducible (monicPolynomial lower) ↔
      ∀ left right : Word e,
        multiplyWords left right ≠ monicWord lower := by
  constructor
  · intro hirr left right hbits
    have hfactor :
        monicPolynomial lower =
          wordPolynomial left * wordPolynomial right :=
      ((multiplyWords_eq_monicWord_iff he left right lower).mp hbits).symm
    have hnonzero : monicPolynomial lower ≠ 0 :=
      (monicPolynomial_monic lower).ne_zero
    have hleft : wordPolynomial left ≠ 0 := by
      intro h
      apply hnonzero
      rw [hfactor, h, zero_mul]
    have hright : wordPolynomial right ≠ 0 := by
      intro h
      apply hnonzero
      rw [hfactor, h, mul_zero]
    have hleftdegree : (wordPolynomial left).natDegree < e :=
      (Polynomial.natDegree_lt_iff_degree_lt hleft).mpr
        (wordPolynomial_degree_lt left)
    have hrightdegree : (wordPolynomial right).natDegree < e :=
      (Polynomial.natDegree_lt_iff_degree_lt hright).mpr
        (wordPolynomial_degree_lt right)
    have hdegree :
        e = (wordPolynomial left).natDegree +
          (wordPolynomial right).natDegree := by
      have h := congrArg Polynomial.natDegree hfactor
      rw [monicPolynomial_natDegree,
        Polynomial.natDegree_mul hleft hright] at h
      exact h
    rcases (irreducible_iff.mp hirr).2 hfactor with hunit | hunit
    · have hzero := Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    · have hzero := Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
  · intro hno
    apply irreducible_iff.mpr
    constructor
    · apply Polynomial.not_isUnit_of_natDegree_pos
      rw [monicPolynomial_natDegree]
      exact he
    · intro left right hfactor
      by_cases hleftunit : IsUnit left
      · exact Or.inl hleftunit
      by_cases hrightunit : IsUnit right
      · exact Or.inr hrightunit
      exfalso
      have hnonzero : monicPolynomial lower ≠ 0 :=
        (monicPolynomial_monic lower).ne_zero
      have hleft : left ≠ 0 := by
        intro h
        apply hnonzero
        rw [hfactor, h, zero_mul]
      have hright : right ≠ 0 := by
        intro h
        apply hnonzero
        rw [hfactor, h, mul_zero]
      have hdegree : e = left.natDegree + right.natDegree := by
        have h := congrArg Polynomial.natDegree hfactor
        rw [monicPolynomial_natDegree,
          Polynomial.natDegree_mul hleft hright] at h
        exact h
      have hleftpositive : 0 < left.natDegree :=
        Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic
          (monicPolynomial_monic lower) hleftunit
          ⟨right, hfactor⟩
      have hrightpositive : 0 < right.natDegree :=
        Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic
          (monicPolynomial_monic lower) hrightunit
          ⟨left, by simpa [mul_comm] using hfactor⟩
      have hleftdegree : left.natDegree < e := by omega
      have hrightdegree : right.natDegree < e := by omega
      have hleftdegree' : left.degree < (e : WithBot ℕ) :=
        (Polynomial.natDegree_lt_iff_degree_lt hleft).mp hleftdegree
      have hrightdegree' : right.degree < (e : WithBot ℕ) :=
        (Polynomial.natDegree_lt_iff_degree_lt hright).mp hrightdegree
      let leftWord := coefficientWord e left
      let rightWord := coefficientWord e right
      have hleftWord : wordPolynomial leftWord = left :=
        wordPolynomial_coefficientWord e left hleftdegree'
      have hrightWord : wordPolynomial rightWord = right :=
        wordPolynomial_coefficientWord e right hrightdegree'
      apply hno leftWord rightWord
      apply (multiplyWords_eq_monicWord_iff
        he leftWord rightWord lower).mpr
      rw [hleftWord, hrightWord]
      exact hfactor.symm
theorem noProperFactors_eq_true_iff_irreducible {e : ℕ}
    (he : 0 < e) (lower : Word e) :
    noProperFactors e lower = true ↔
      Irreducible (monicPolynomial lower) := by
  rw [noProperFactors_eq_true_iff]
  exact (monicPolynomial_irreducible_iff he lower).symm
def findIrreducibleWord? (e : ℕ) : Option (Word e) :=
  (allWords e).find? (noProperFactors e)
theorem findIrreducibleWord?_some {e : ℕ} (word : Word e)
    (h : findIrreducibleWord? e = some word) :
    noProperFactors e word = true :=
  List.find?_some h
theorem findIrreducibleWord?_exists
    (e : ℕ) (he : 0 < e) :
    ∃ word : Word e,
      findIrreducibleWord? e = some word ∧
        Irreducible (monicPolynomial word) := by
  obtain ⟨candidate, hirr⟩ := exists_monic_irreducible_word e he
  have hcandidate : noProperFactors e candidate = true :=
    (noProperFactors_eq_true_iff_irreducible he candidate).mpr hirr
  cases hfind : findIrreducibleWord? e with
  | none =>
      exfalso
      have hnone :
          ∀ word ∈ allWords e,
            ¬ noProperFactors e word = true := by
        exact List.find?_eq_none.mp hfind
      exact hnone candidate (mem_allWords candidate) hcandidate
  | some word =>
      refine ⟨word, rfl, ?_⟩
      apply (noProperFactors_eq_true_iff_irreducible he word).mp
      exact findIrreducibleWord?_some word hfind
def irreducibleWord (e : ℕ) : Word e :=
  (findIrreducibleWord? e).getD fun _ => false
theorem irreducibleWord_irreducible (e : ℕ) (he : 0 < e) :
    Irreducible (monicPolynomial (irreducibleWord e)) := by
  obtain ⟨word, hword, hirr⟩ := findIrreducibleWord?_exists e he
  simpa [irreducibleWord, hword] using hirr
def xorAt {d : ℕ} (word : Word d) (index : Fin d) (bit : Bool) : Word d :=
  fun i => if i = index then Bool.xor (word i) bit else word i
theorem wordPolynomial_xorAt {d : ℕ}
    (word : Word d) (index : Fin d) (bit : Bool) :
    wordPolynomial (xorAt word index bit) =
      wordPolynomial word +
        Polynomial.monomial index.val (bitValue bit) := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < d
  · let i : Fin d := ⟨k, hk⟩
    change
      (wordPolynomial (xorAt word index bit)).coeff i.val =
        (wordPolynomial word +
          Polynomial.monomial index.val (bitValue bit)).coeff i.val
    rw [Polynomial.coeff_add, wordPolynomial_coeff_fin,
      wordPolynomial_coeff_fin, Polynomial.coeff_monomial]
    by_cases hi : i = index
    · subst index
      simp [xorAt, bitValue_xor]
    · have hval : index.val ≠ i.val := by
        intro h
        exact hi (Fin.ext h.symm)
      simp [xorAt, hi, hval]
  · have hlarge : d ≤ k := Nat.le_of_not_gt hk
    have hindex : index.val ≠ k := by
      have hlt := index.isLt
      omega
    rw [wordPolynomial_coeff_eq_zero _ k hlarge,
      Polynomial.coeff_add,
      wordPolynomial_coeff_eq_zero _ k hlarge,
      Polynomial.coeff_monomial]
    simp [hindex]
def shiftXor {e : ℕ} (lower : Word e) (degree : ℕ)
    (word : Word (2 * e)) : Word (2 * e) :=
  (List.finRange e).foldl
    (fun accumulator i =>
      if h : degree - e + i.val < 2 * e then
        xorAt accumulator ⟨degree - e + i.val, h⟩ (lower i)
      else
        accumulator)
    word
def reduceAt {e : ℕ} (lower : Word e) (degree : ℕ)
    (word : Word (2 * e)) : Word (2 * e) :=
  if hd : e ≤ degree ∧ degree < 2 * e then
    let leading : Fin (2 * e) := ⟨degree, hd.2⟩
    if word leading then
      shiftXor lower degree (xorAt word leading true)
    else
      word
  else
    word
def reduceProduct {e : ℕ} (lower : Word e)
    (word : Word (2 * e)) : Word (2 * e) :=
  (List.range e).foldl
    (fun accumulator offset =>
      reduceAt lower (2 * e - 1 - offset) accumulator)
    word
def multiplyMod {e : ℕ}
    (lower left right : Word e) : Word e :=
  fun i =>
    (reduceProduct lower (multiplyWords left right))
      ⟨i.val, by
        have hi := i.isLt
        omega⟩
noncomputable def selectedPolynomial (e : ℕ) : (ZMod 2)[X] :=
  monicPolynomial (irreducibleWord e)
theorem selectedPolynomial_monic (e : ℕ) :
    (selectedPolynomial e).Monic :=
  monicPolynomial_monic (irreducibleWord e)
theorem selectedPolynomial_natDegree (e : ℕ) :
    (selectedPolynomial e).natDegree = e :=
  monicPolynomial_natDegree (irreducibleWord e)
theorem selectedPolynomial_irreducible (e : ℕ) (he : 0 < e) :
    Irreducible (selectedPolynomial e) :=
  irreducibleWord_irreducible e he
abbrev Extension (e : ℕ) :=
  AdjoinRoot (selectedPolynomial e)
noncomputable def extensionBasis (e : ℕ) :
    Module.Basis (Fin e) (ZMod 2) (Extension e) :=
  (AdjoinRoot.powerBasisAux' (selectedPolynomial_monic e)).reindex
    (finCongr (selectedPolynomial_natDegree e))
noncomputable instance extensionFintype (e : ℕ) :
    Fintype (Extension e) :=
  Fintype.ofEquiv (Fin e → ZMod 2)
    (extensionBasis e).equivFun.toEquiv.symm
theorem extension_card (e : ℕ) :
    Fintype.card (Extension e) = 2 ^ e := by
  simpa using Module.card_fintype (extensionBasis e)
noncomputable def extensionAlgEquivGaloisField (e : ℕ) (he : 0 < e) :
    Extension e ≃ₐ[ZMod 2] GaloisField 2 e := by
  letI : Fact (Irreducible (selectedPolynomial e)) :=
    ⟨selectedPolynomial_irreducible e he⟩
  exact GaloisField.algEquivGaloisFieldOfFintype 2 e
    (extension_card e)

def zeroWord (degree : ℕ) : Word degree :=
  fun _ => false

theorem wordPolynomial_foldl_xorAt {d : ℕ} {α : Type}
    (items : List α) (index : α → Fin d) (bit : α → Bool)
    (word : Word d) :
    wordPolynomial
        (items.foldl (fun accumulator item =>
          xorAt accumulator (index item) (bit item)) word) =
      wordPolynomial word +
        (items.map fun item =>
          Polynomial.monomial (index item).val
            (bitValue (bit item))).sum := by
  induction items generalizing word with
  | nil => simp
  | cons item rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (xorAt word (index item) (bit item)),
        wordPolynomial_xorAt]
      ac_rfl
theorem finRange_polynomial_sum {e : ℕ}
    (f : Fin e → (ZMod 2)[X]) :
    ((List.finRange e).map f).sum = ∑ i : Fin e, f i := by
  rfl
theorem wordPolynomial_shiftXor {e : ℕ}
    (lower : Word e) (degree : ℕ) (word : Word (2 * e))
    (hdegree : e ≤ degree ∧ degree < 2 * e) :
    wordPolynomial (shiftXor lower degree word) =
      wordPolynomial word +
        Polynomial.X ^ (degree - e) * wordPolynomial lower := by
  classical
  have hbound (i : Fin e) : degree - e + i.val < 2 * e := by
    have hi := i.isLt
    omega
  let shiftedIndex : Fin e → Fin (2 * e) :=
    fun i => ⟨degree - e + i.val, hbound i⟩
  have hstep :
      (fun (accumulator : Word (2 * e)) (i : Fin e) =>
        if h : degree - e + i.val < 2 * e then
          xorAt accumulator ⟨degree - e + i.val, h⟩ (lower i)
        else accumulator) =
      (fun accumulator i =>
        xorAt accumulator (shiftedIndex i) (lower i)) := by
    funext accumulator i
    simp [shiftedIndex, hbound i]
  unfold shiftXor
  rw [hstep, wordPolynomial_foldl_xorAt,
    finRange_polynomial_sum]
  congr 1
  simp [wordPolynomial, Finset.mul_sum,
    Polynomial.X_pow_eq_monomial,
    Polynomial.monomial_mul_monomial,
    shiftedIndex]
theorem shiftXor_preserves_ge {e : ℕ}
    (lower : Word e) (degree : ℕ) (word : Word (2 * e))
    (hdegree : e ≤ degree)
    (index : Fin (2 * e)) (hindex : degree ≤ index.val) :
    shiftXor lower degree word index = word index := by
  unfold shiftXor
  let step : Word (2 * e) → Fin e → Word (2 * e) :=
    fun accumulator i =>
      if h : degree - e + i.val < 2 * e then
        xorAt accumulator ⟨degree - e + i.val, h⟩ (lower i)
      else accumulator
  change ((List.finRange e).foldl step word) index = word index
  refine List.foldlRecOn (List.finRange e) step
    (motive := fun accumulator => accumulator index = word index)
    rfl ?_
  intro accumulator hacc i _
  dsimp [step]
  split
  · rename_i hbound
    have hne :
        index ≠ (⟨degree - e + i.val, hbound⟩ : Fin (2 * e)) := by
      intro h
      have hv := congrArg (fun j : Fin (2 * e) => j.val) h
      change index.val = degree - e + i.val at hv
      have hi := i.isLt
      omega
    simpa [xorAt, hne] using hacc
  · exact hacc
theorem reduceAt_quotient {e : ℕ}
    (lower : Word e) (degree : ℕ) (word : Word (2 * e)) :
    (AdjoinRoot.mk (monicPolynomial lower))
      (wordPolynomial (reduceAt lower degree word)) =
      (AdjoinRoot.mk (monicPolynomial lower))
        (wordPolynomial word) := by
  unfold reduceAt
  split
  · rename_i hdegree
    dsimp only
    split
    · rename_i hbit
      let leading : Fin (2 * e) := ⟨degree, hdegree.2⟩
      have hpoly :
          wordPolynomial
            (shiftXor lower degree (xorAt word leading true)) =
          wordPolynomial word +
            Polynomial.X ^ (degree - e) * monicPolynomial lower := by
        rw [wordPolynomial_shiftXor lower degree
          (xorAt word leading true) hdegree,
          wordPolynomial_xorAt]
        simp only [leading, bitValue, ↓reduceIte,
          ← Polynomial.X_pow_eq_monomial]
        unfold monicPolynomial
        rw [mul_add, ← pow_add, Nat.sub_add_cancel hdegree.1]
        ring
      rw [hpoly, map_add, map_mul, AdjoinRoot.mk_self,
        mul_zero, add_zero]
    · rfl
  · rfl
theorem reduceAt_leading_zero {e : ℕ}
    (lower : Word e) (degree : ℕ) (word : Word (2 * e))
    (hdegree : e ≤ degree ∧ degree < 2 * e) :
    reduceAt lower degree word
      (⟨degree, hdegree.2⟩ : Fin (2 * e)) = false := by
  unfold reduceAt
  rw [dif_pos hdegree]
  by_cases hbit : word ⟨degree, hdegree.2⟩ = true
  · simp only [hbit, ↓reduceIte]
    rw [shiftXor_preserves_ge lower degree
      (xorAt word ⟨degree, hdegree.2⟩ true)
      hdegree.1 ⟨degree, hdegree.2⟩ (le_refl degree)]
    simp [xorAt, hbit]
  · simp [hbit]
theorem reduceAt_preserves_above {e : ℕ}
    (lower : Word e) (degree : ℕ) (word : Word (2 * e))
    (index : Fin (2 * e)) (habove : degree < index.val) :
    reduceAt lower degree word index = word index := by
  unfold reduceAt
  split
  · rename_i hdegree
    dsimp only
    split
    · rename_i hbit
      rw [shiftXor_preserves_ge lower degree
        (xorAt word ⟨degree, hdegree.2⟩ true)
        hdegree.1 index (Nat.le_of_lt habove)]
      have hne : index ≠ (⟨degree, hdegree.2⟩ : Fin (2 * e)) := by
        intro h
        have hv := congrArg (fun j : Fin (2 * e) => j.val) h
        change index.val = degree at hv
        omega
      simp [xorAt, hne]
    · rfl
  · rfl
def reducePrefix {e : ℕ} (lower : Word e) (count : ℕ)
    (word : Word (2 * e)) : Word (2 * e) :=
  (List.range count).foldl
    (fun accumulator offset =>
      reduceAt lower (2 * e - 1 - offset) accumulator)
    word
theorem reducePrefix_succ {e : ℕ}
    (lower : Word e) (count : ℕ) (word : Word (2 * e)) :
    reducePrefix lower (count + 1) word =
      reduceAt lower (2 * e - 1 - count)
        (reducePrefix lower count word) := by
  simp [reducePrefix, List.range_succ, List.foldl_append]
theorem reducePrefix_quotient {e : ℕ}
    (lower : Word e) (count : ℕ) (word : Word (2 * e)) :
    (AdjoinRoot.mk (monicPolynomial lower))
      (wordPolynomial (reducePrefix lower count word)) =
      (AdjoinRoot.mk (monicPolynomial lower))
        (wordPolynomial word) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [show count + 1 = Nat.succ count by omega]
      rw [reducePrefix_succ]
      exact (reduceAt_quotient lower (2 * e - 1 - count)
        (reducePrefix lower count word)).trans ih
theorem reducePrefix_high_zero {e : ℕ}
    (lower : Word e) (count : ℕ) (word : Word (2 * e))
    (hcount : count ≤ e) (index : Fin (2 * e))
    (hindex : 2 * e - count ≤ index.val) :
    reducePrefix lower count word index = false := by
  induction count generalizing word with
  | zero =>
      have hi := index.isLt
      simp at hindex
      omega
  | succ count ih =>
      have hcount' : count < e := by omega
      let degree := 2 * e - 1 - count
      have hdegree : e ≤ degree ∧ degree < 2 * e := by
        dsimp [degree]
        omega
      have hindex' : degree ≤ index.val := by
        dsimp [degree]
        omega
      rw [reducePrefix_succ]
      by_cases heq : index.val = degree
      · have hfin : index = (⟨degree, hdegree.2⟩ : Fin (2 * e)) :=
          Fin.ext heq
        rw [hfin]
        exact reduceAt_leading_zero lower degree
          (reducePrefix lower count word) hdegree
      · have habove : degree < index.val := by omega
        rw [reduceAt_preserves_above lower degree
          (reducePrefix lower count word) index habove]
        apply ih word
        · omega
        · dsimp [degree] at habove
          omega
theorem reduceProduct_quotient {e : ℕ}
    (lower : Word e) (word : Word (2 * e)) :
    (AdjoinRoot.mk (monicPolynomial lower))
      (wordPolynomial (reduceProduct lower word)) =
      (AdjoinRoot.mk (monicPolynomial lower))
        (wordPolynomial word) :=
  reducePrefix_quotient lower e word
theorem reduceProduct_high_zero {e : ℕ}
    (lower : Word e) (word : Word (2 * e))
    (index : Fin (2 * e)) (hindex : e ≤ index.val) :
    reduceProduct lower word index = false := by
  apply reducePrefix_high_zero lower e word (le_refl e) index
  omega
def truncateWord {e : ℕ} (word : Word (2 * e)) : Word e :=
  fun i => word ⟨i.val, by
    have hi := i.isLt
    omega⟩
theorem wordPolynomial_truncateWord {e : ℕ}
    (word : Word (2 * e))
    (hzero : ∀ index : Fin (2 * e),
      e ≤ index.val → word index = false) :
    wordPolynomial (truncateWord word) = wordPolynomial word := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < e
  · let low : Fin e := ⟨k, hk⟩
    let high : Fin (2 * e) := ⟨k, by omega⟩
    change
      (wordPolynomial (truncateWord word)).coeff low.val =
        (wordPolynomial word).coeff high.val
    rw [wordPolynomial_coeff_fin, wordPolynomial_coeff_fin]
    rfl
  · have hlarge : e ≤ k := Nat.le_of_not_gt hk
    rw [wordPolynomial_coeff_eq_zero _ k hlarge]
    by_cases hk' : k < 2 * e
    · let index : Fin (2 * e) := ⟨k, hk'⟩
      have hz := hzero index hlarge
      have hc := wordPolynomial_coeff_fin word index
      change 0 = (wordPolynomial word).coeff index.val
      rw [hc, hz]
      decide
    · have hlarge' : 2 * e ≤ k := Nat.le_of_not_gt hk'
      rw [wordPolynomial_coeff_eq_zero word k hlarge']
theorem multiplyMod_quotient {degree : ℕ}
    (lower left right : Word degree) :
    (AdjoinRoot.mk (monicPolynomial lower))
      (wordPolynomial (multiplyMod lower left right)) =
      (AdjoinRoot.mk (monicPolynomial lower)) (wordPolynomial left) *
        (AdjoinRoot.mk (monicPolynomial lower)) (wordPolynomial right) := by
  change
    (AdjoinRoot.mk (monicPolynomial lower))
      (wordPolynomial
        (truncateWord (reduceProduct lower (multiplyWords left right)))) = _
  rw [wordPolynomial_truncateWord
    (reduceProduct lower (multiplyWords left right))
    (reduceProduct_high_zero lower (multiplyWords left right)),
    reduceProduct_quotient, wordPolynomial_multiplyWords, map_mul]

def unitWord {d : ℕ} (k : Fin d) : Word d := fun j => decide (j = k)

noncomputable def wordElement {d : ℕ} (x : Word d) : Extension d :=
  AdjoinRoot.mk (selectedPolynomial d) (wordPolynomial x)

theorem wordElement_multiply {d : ℕ} (x y : Word d) :
    wordElement (multiplyMod (irreducibleWord d) x y) = wordElement x * wordElement y :=
  multiplyMod_quotient (irreducibleWord d) x y

theorem extensionBasis_read {d : ℕ} (x : Word d) (k : Fin d) :
    (extensionBasis d).repr (wordElement x) k = bitValue (x k) := by
  unfold extensionBasis wordElement
  rw [Module.Basis.repr_reindex_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]
  have low : (wordPolynomial x).degree < (selectedPolynomial d).degree := by
    rw [Polynomial.degree_eq_natDegree (selectedPolynomial_monic d).ne_zero,selectedPolynomial_natDegree]
    exact wordPolynomial_degree_lt x
  rw [(Polynomial.modByMonic_eq_self_iff (selectedPolynomial_monic d)).mpr low]
  exact wordPolynomial_coeff_fin x k

theorem wordElement_unit {d : ℕ} (k : Fin d) : wordElement (unitWord k) = extensionBasis d k := by
  apply (extensionBasis d).repr.injective
  ext j
  rw [extensionBasis_read,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases same : j = k
  · subst j
    simp [unitWord,bitValue]
  · simp [unitWord,bitValue,same,Ne.symm same]

/-- Evaluate the field trace by summing the diagonal entries of multiplication in the word basis. -/
def traceWord {d : ℕ} (x : Word d) : ZMod 2 :=
  ∑ i : Fin d, bitValue (multiplyMod (irreducibleWord d) x (unitWord i) i)

theorem traceWord_correct {d : ℕ} (x : Word d) :
    traceWord x = Algebra.trace (ZMod 2) (Extension d) (wordElement x) := by
  rw [Algebra.trace_eq_matrix_trace (extensionBasis d),Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag,Algebra.leftMulMatrix_eq_repr_mul]
  rw [← wordElement_unit,← wordElement_multiply,extensionBasis_read]

noncomputable def fieldBasis (d : ℕ) (positive : 0 < d) :
    Module.Basis (Fin d) (ZMod 2) (GaloisField 2 d) :=
  (extensionBasis d).map (extensionAlgEquivGaloisField d positive).toLinearEquiv

end RSGPaper.QuarticBinaryField

end


