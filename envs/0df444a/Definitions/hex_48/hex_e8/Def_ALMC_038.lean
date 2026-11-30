-- Prove2me | Definitions.hex_48.hex_e8.Def_ALMC_038
-- name    : ALMC_038
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:47:41.69317+00:00
-- url     : https://prove2.me/theorems/48e89ea5-40fe-5a06-a7f2-8a832deadf1d
-- title:
--   Almost-linear modular composition library, part 038
-- statement:
--   Part `ALMC_038` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.ChainExponents`, `Solutions.AL.BasisMomentBlocks`, `Solutions.AL.BasisMomentSeedCircuit` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_031`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_1b.hex_e5.Def_ALMC_031

section
namespace AlmostLinear
def partialExponents : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: es, h =>
      if h ≤ r then h :: List.replicate es.length 0
      else r :: partialExponents es (h - r)
theorem partialExponents_length (es : List ℕ) (h : ℕ) :
    (partialExponents es h).length = es.length := by
  induction es generalizing h with
  | nil => rfl
  | cons r es ih =>
      simp only [partialExponents]
      split_ifs <;> simp [ih]
theorem partialExponents_pow (es : List ℕ) (h : ℕ) :
    (partialExponents es h).map (2 ^ ·) = partialRadices es h := by
  induction es generalizing h with
  | nil => rfl
  | cons r es ih =>
      simp only [partialExponents, partialRadices]
      split_ifs <;> simp [ih]
theorem partialExponents_sum (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum) :
    (partialExponents es h).sum = h := by
  induction es generalizing h with
  | nil =>
      have hh0 : h = 0 := by simpa using hh
      simp [hh0, partialExponents]
  | cons r es ih =>
      simp only [partialExponents]
      split_ifs with hhr
      · simp
      · have htail : h - r ≤ es.sum := by simp only [List.sum_cons] at hh; omega
        simp only [List.sum_cons]
        rw [ih (h - r) htail]
        omega
def chainExponents (es : List ℕ) (h : ℕ) : List ℕ :=
  partialExponents es h ++ [es.sum - h]
theorem chainExponents_length (es : List ℕ) (h : ℕ) :
    (chainExponents es h).length = es.length + 1 := by
  simp [chainExponents, partialExponents_length]
theorem chainExponents_sum (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum) :
    (chainExponents es h).sum = es.sum := by
  rw [chainExponents, List.sum_append, partialExponents_sum es h hh]
  simp only [List.sum_singleton]
  omega
theorem chainExponents_pow (es : List ℕ) (h : ℕ) :
    (chainExponents es h).map (2 ^ ·) = chainRadices es h := by
  simp [chainExponents, partialExponents_pow, chainRadices]
def chainExponent (es : List ℕ) (h : ℕ) (i : Fin (es.length + 1)) : ℕ :=
  ((chainExponents es h)[i.val]?).getD 0
private theorem get_map {α β : Type*} (f : α → β) (xs : List α) (i : Fin xs.length) :
    (xs.map f).get ⟨i.val, by simp⟩ = f (xs.get i) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
theorem chainExponent_pow (es : List ℕ) (h : ℕ) (i : Fin (es.length + 1)) :
    2 ^ chainExponent es h i = (chainRadices es h).get
      ⟨i.val, by rw [chainRadices_length]; exact i.isLt⟩ := by
  have hopt := congrArg (fun xs : List ℕ => xs[i.val]?) (chainExponents_pow es h)
  simp only [List.getElem?_map] at hopt
  have hle : i.val < (chainExponents es h).length := by
    rw [chainExponents_length]
    exact i.isLt
  have hr : i.val < (chainRadices es h).length := by
    rw [chainRadices_length]
    exact i.isLt
  simp only [List.getElem?_eq_getElem hle, List.getElem?_eq_getElem hr] at hopt
  simpa [chainExponent, List.getElem?_eq_getElem hle] using hopt
private theorem sum_getElemD (xs : List ℕ) :
    (∑ i : Fin xs.length, ((xs[i.val]?).getD 0)) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      change (∑ i : Fin (xs.length + 1), (((x :: xs)[i.val]?).getD 0)) = x + xs.sum
      rw [Fin.sum_univ_succ]
      change x + (∑ i : Fin xs.length, ((xs[i.val]?).getD 0)) = x + xs.sum
      rw [ih]
theorem sum_chainExponent (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum) :
    (∑ i : Fin (es.length + 1), chainExponent es h i) = es.sum := by
  rw [← chainExponents_sum es h hh]
  let e : Fin (chainExponents es h).length ≃ Fin (es.length + 1) :=
    finCongr (chainExponents_length es h)
  have hs := Fintype.sum_equiv e
    (fun i => chainExponent es h (e i))
    (fun i => chainExponent es h i) (by intro i; rfl)
  rw [← hs]
  simp [chainExponent, e, finCongr]
end AlmostLinear
end
section
namespace AlmostLinear
def basisMomentBlockRadices (es : List ℕ) (h : ℕ) : List ℕ :=
  momentBoxRadices (activeIndex es h) (List.replicate (es.length + 1) 1)
abbrev BasisMomentBlockIndex (es : List ℕ) (h : ℕ) :=
  ↥(digitBox (basisMomentBlockRadices es h))
def basisMomentBlockCount (es : List ℕ) (h : ℕ) : ℕ :=
  MixedRadix.capacity (basisMomentBlockRadices es h)
theorem basisMomentBlockRadices_length (es : List ℕ) (h : ℕ) :
    (basisMomentBlockRadices es h).length = es.length + 1 := by
  simp [basisMomentBlockRadices, momentBoxRadices_length]
private theorem capacity_replicate_one (n : ℕ) :
    MixedRadix.capacity (List.replicate n 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, MixedRadix.capacity, ih]
theorem basisMomentBlockCount_eq (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    basisMomentBlockCount es h = 3 * 2 ^ es.length := by
  change MixedRadix.capacity (momentBoxRadices (activeIndex es h)
    (List.replicate (es.length + 1) 1)) = 3 * 2 ^ es.length
  rw [momentBoxRadices_capacity]
  · simp only [List.length_replicate]
    rw [Nat.add_sub_cancel]
    rw [capacity_replicate_one]
    simp
  · simp only [List.length_replicate]
    exact (activeIndex_lt_length es h hh).trans (Nat.lt_succ_self _)
theorem basisMomentBlockIndex_card (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Fintype.card (BasisMomentBlockIndex es h) = 3 * 2 ^ es.length := by
  rw [Fintype.card_coe, digitBox_card]
  exact basisMomentBlockCount_eq es h hh
theorem mixedRadix_digits_append (ds ts : List ℕ) (e : ℕ) :
    MixedRadix.digits (ds ++ ts) e =
      MixedRadix.digits ds e ++
        MixedRadix.digits ts (e / MixedRadix.capacity ds) := by
  induction ds generalizing e with
  | nil => simp [MixedRadix.digits, MixedRadix.capacity]
  | cons d ds ih =>
      simp only [List.cons_append, MixedRadix.digits, MixedRadix.capacity]
      rw [ih (e / d), Nat.div_div_eq_div_mul]
private theorem map_double_eq_zip (ds : List ℕ) :
    List.map (2 * ·) ds = List.zipWith (· * ·) (List.replicate ds.length 2) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.length_cons, List.map_cons, List.replicate_succ, List.zipWith]
      rw [ih]
theorem momentBoxRadices_replicate_factor (j : ℕ) (ds : List ℕ) :
    momentBoxRadices j ds = List.zipWith (· * ·)
      (momentBoxRadices j (List.replicate ds.length 1)) ds := by
  induction ds generalizing j with
  | nil => cases j <;> rfl
  | cons d ds ih =>
      cases j with
      | zero =>
          simp [momentBoxRadices, List.replicate_succ, map_double_eq_zip]
      | succ j => simp [momentBoxRadices, List.replicate_succ, ih]
theorem chainIndex_eq_digits (es : List ℕ) (h e : ℕ)
    (hh : h ≤ es.sum) (he : e < 2 ^ es.sum) :
    chainIndex es h e = MixedRadix.digits (chainRadices es h) e := by
  have hquot : e / 2 ^ h < 2 ^ (es.sum - h) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ h)).2
    simpa [← pow_add, Nat.sub_add_cancel hh] using he
  rw [chainRadices, mixedRadix_digits_append, partialRadices_capacity es h hh]
  simp only [chainIndex, MixedRadix.digits]
  rw [Nat.mod_eq_of_lt hquot]
def splitMomentDigits : List ℕ → List ℕ → List ℕ × List ℕ
  | d :: ds, g :: gs =>
      let tail := splitMomentDigits ds gs
      (g % d :: tail.1, g / d :: tail.2)
  | _, _ => ([], [])
theorem splitMomentDigits_valid (ds bs gs : List ℕ)
    (hbs : bs.length = ds.length) (hgs : gs.length = ds.length)
    (hvalid : List.Forall₂ (· < ·) gs (List.zipWith (· * ·) ds bs)) :
    MixedRadix.Valid ds (splitMomentDigits ds gs).1 ∧
      MixedRadix.Valid bs (splitMomentDigits ds gs).2 := by
  induction ds generalizing bs gs with
  | nil => cases bs <;> cases gs <;> simp [splitMomentDigits, MixedRadix.Valid] at hbs hgs ⊢
  | cons d ds ih =>
      cases bs with
      | nil => simp at hbs
      | cons b bs =>
          cases gs with
          | nil => simp at hgs
          | cons g gs =>
              simp only [List.zipWith, List.forall₂_cons] at hvalid
              rcases hvalid with ⟨hg, htail⟩
              have hbs' : bs.length = ds.length := by simpa using hbs
              have hgs' : gs.length = ds.length := by simpa using hgs
              have hd : 0 < d := by
                by_contra hnot
                have : d = 0 := Nat.eq_zero_of_not_pos hnot
                simp [this] at hg
              have hmod : g % d < d := Nat.mod_lt g hd
              have hdiv : g / d < b := by
                apply (Nat.div_lt_iff_lt_mul hd).2
                simpa [Nat.mul_comm] using hg
              have hrec := ih bs gs hbs' hgs' htail
              constructor
              · exact ⟨by simpa [splitMomentDigits] using hmod, hrec.1⟩
              · exact ⟨by simpa [splitMomentDigits] using hdiv, hrec.2⟩
theorem splitMomentDigits_local_length (ds gs : List ℕ)
    (hlen : gs.length = ds.length) :
    (splitMomentDigits ds gs).1.length = ds.length := by
  induction ds generalizing gs with
  | nil => cases gs <;> simp [splitMomentDigits] at *
  | cons d ds ih =>
      cases gs with
      | nil => simp at hlen
      | cons g gs =>
          have ht : gs.length = ds.length := by simpa using hlen
          simp [splitMomentDigits, ih gs ht]
theorem splitMomentDigits_block_length (ds gs : List ℕ)
    (hlen : gs.length = ds.length) :
    (splitMomentDigits ds gs).2.length = ds.length := by
  induction ds generalizing gs with
  | nil => cases gs <;> simp [splitMomentDigits] at *
  | cons d ds ih =>
      cases gs with
      | nil => simp at hlen
      | cons g gs =>
          have ht : gs.length = ds.length := by simpa using hlen
          simp [splitMomentDigits, ih gs ht]
theorem splitMomentDigits_identity (ds gs : List ℕ)
    (hlen : gs.length = ds.length) :
    digitAdd (splitMomentDigits ds gs).1
      (List.zipWith (fun d b => d * b) ds (splitMomentDigits ds gs).2) = gs := by
  induction ds generalizing gs with
  | nil => cases gs <;> simp [splitMomentDigits, digitAdd] at *
  | cons d ds ih =>
      cases gs with
      | nil => simp at hlen
      | cons g gs =>
          have ht : gs.length = ds.length := by simpa using hlen
          simp only [splitMomentDigits, digitAdd, List.zipWith]
          rw [ih gs ht]
          congr 1
          exact Nat.mod_add_div g d
theorem valid_to_forall₂_lt (ds gs : List ℕ) (h : MixedRadix.Valid ds gs) :
    List.Forall₂ (· < ·) gs ds := by
  induction ds generalizing gs with
  | nil => cases gs <;> simp_all [MixedRadix.Valid]
  | cons d ds ih =>
      cases gs with
      | nil => simp [MixedRadix.Valid] at h
      | cons g gs =>
          simp only [MixedRadix.Valid, List.forall₂_cons] at h ⊢
          exact ⟨h.1, ih gs h.2⟩
private theorem momentBoxRadices_replicate_le_three (j n : ℕ) :
    ∀ d ∈ momentBoxRadices j (List.replicate n 1), d ≤ 3 := by
  induction n generalizing j with
  | zero => cases j <;> simp [momentBoxRadices]
  | succ n ih =>
      cases j with
      | zero =>
          simp [momentBoxRadices, List.replicate_succ]
      | succ j =>
          intro d hd
          simp only [momentBoxRadices, List.replicate_succ, List.mem_cons] at hd
          rcases hd with rfl | hd
          · omega
          · exact ih j d hd
private theorem zipWith_mul_comm (xs ys : List ℕ) :
    List.zipWith (· * ·) xs ys = List.zipWith (· * ·) ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.zipWith]
  | cons x xs ih =>
      cases ys with
      | nil => simp [List.zipWith]
      | cons y ys => simp [List.zipWith, Nat.mul_comm, ih]
theorem basisMomentRadices_factor (es : List ℕ) (h : ℕ) :
    basisMomentRadices es h = List.zipWith (· * ·)
      (chainRadices es h) (basisMomentBlockRadices es h) := by
  unfold basisMomentRadices basisMomentBlockRadices
  rw [momentBoxRadices_replicate_factor, chainRadices_length]
  exact zipWith_mul_comm _ _
private theorem zipWith_map_pow (xs ys : List ℕ) :
    List.zipWith (· * ·) (xs.map (2 ^ ·)) ys =
      List.zipWith (fun e b => 2 ^ e * b) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.zipWith]
  | cons x xs ih =>
      cases ys with
      | nil => simp [List.zipWith]
      | cons y ys => simp [List.zipWith, ih]
def basisMomentLocalDigits (es : List ℕ) (h : ℕ)
    (γ : BasisMomentIndex es h) : List ℕ :=
  (splitMomentDigits (chainRadices es h) γ.1).1
def basisMomentBlockDigits (es : List ℕ) (h : ℕ)
    (γ : BasisMomentIndex es h) : List ℕ :=
  (splitMomentDigits (chainRadices es h) γ.1).2
def basisMomentOffset (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) : List ℕ :=
  List.zipWith (· * ·) (chainRadices es h) β.1
theorem basisMomentOffset_dyadic (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) :
    basisMomentOffset es h β = List.zipWith (fun e ε => 2 ^ e * ε)
      (chainExponents es h) β.1 := by
  rw [basisMomentOffset, ← chainExponents_pow]
  exact zipWith_map_pow _ _
theorem basisMomentSplit_valid (es : List ℕ) (h : ℕ) (_hh : h < es.sum)
    (γ : BasisMomentIndex es h) :
    MixedRadix.Valid (chainRadices es h) (basisMomentLocalDigits es h γ) ∧
      MixedRadix.Valid (basisMomentBlockRadices es h) (basisMomentBlockDigits es h γ) := by
  have hγ : MixedRadix.Valid (basisMomentRadices es h) γ.1 :=
    (mem_digitBox_iff _ _).mp γ.2
  have hγ' : List.Forall₂ (· < ·) γ.1 (basisMomentRadices es h) :=
    valid_to_forall₂_lt _ _ hγ
  have hγ'' : List.Forall₂ (· < ·) γ.1
      (List.zipWith (· * ·) (chainRadices es h) (basisMomentBlockRadices es h)) := by
    simpa only [basisMomentRadices_factor] using hγ'
  have hlen : γ.1.length = (chainRadices es h).length := by
    calc
      γ.1.length = (basisMomentRadices es h).length := valid_length_eq _ _ hγ
      _ = (chainRadices es h).length := by
        rw [basisMomentRadices_length, chainRadices_length]
  exact splitMomentDigits_valid (chainRadices es h) (basisMomentBlockRadices es h)
    γ.1 (by rw [basisMomentBlockRadices_length, chainRadices_length]) hlen
    hγ''
def basisMomentBlockIndexOf (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (γ : BasisMomentIndex es h) : BasisMomentBlockIndex es h :=
  ⟨basisMomentBlockDigits es h γ,
    (mem_digitBox_iff _ _).2 (basisMomentSplit_valid es h hh γ).2⟩
def basisMomentLocalColumn (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (γ : BasisMomentIndex es h) : Fin (2 ^ es.sum) := by
  have hencode := MixedRadix.encode_lt_capacity _ _
    (basisMomentSplit_valid es h hh γ).1
  rw [chainRadices_capacity es h (by omega)] at hencode
  exact ⟨_, hencode⟩
theorem basisMomentOffset_length (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) :
    (basisMomentOffset es h β).length = es.length + 1 := by
  have hblock := valid_length_eq (basisMomentBlockRadices es h)
    β.1 ((mem_digitBox_iff _ _).mp β.2)
  rw [basisMomentOffset, List.length_zipWith, chainRadices_length]
  rw [hblock, basisMomentBlockRadices_length]
  simp
theorem basisMomentOffset_get (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) (i : Fin (es.length + 1)) :
    (basisMomentOffset es h β)[i.val]'(by
      rw [basisMomentOffset_length]
      exact i.isLt) =
      2 ^ (chainExponents es h)[i.val]'(by
        rw [chainExponents_length]
        exact i.isLt) *
        β.1[i.val]'(by
          have hv := (mem_digitBox_iff _ _).mp β.2
          rw [valid_length_eq _ _ hv, basisMomentBlockRadices_length]
          exact i.isLt) := by
  simp only [basisMomentOffset_dyadic, List.getElem_zipWith]
theorem basisMomentOffset_eq_ofFn (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) :
    basisMomentOffset es h β = List.ofFn (fun i : Fin (es.length + 1) =>
      2 ^ (chainExponents es h)[i.val]'(by
        rw [chainExponents_length]
        exact i.isLt) *
        β.1[i.val]'(by
          have hv := (mem_digitBox_iff _ _).mp β.2
          rw [valid_length_eq _ _ hv, basisMomentBlockRadices_length]
          exact i.isLt)) := by
  apply List.ext_getElem
  · rw [basisMomentOffset_length, List.length_ofFn]
  · intro k hk₁ hk₂
    rw [basisMomentOffset_length] at hk₁
    let i : Fin (es.length + 1) := ⟨k, hk₁⟩
    simpa only [List.getElem_ofFn] using basisMomentOffset_get es h β i
theorem basisMomentBlockRadices_le_three (es : List ℕ) (h : ℕ) :
    ∀ d ∈ basisMomentBlockRadices es h, d ≤ 3 := by
  exact momentBoxRadices_replicate_le_three (activeIndex es h) (es.length + 1)
theorem valid_digits_lt_three (rs gs : List ℕ)
    (hvalid : MixedRadix.Valid rs gs)
    (hmax : ∀ r ∈ rs, r ≤ 3) : ∀ g ∈ gs, g < 3 := by
  induction rs generalizing gs with
  | nil => cases gs <;> simp_all [MixedRadix.Valid]
  | cons r rs ih =>
      cases gs with
      | nil => simp [MixedRadix.Valid] at hvalid
      | cons g gs =>
          change g < r ∧ MixedRadix.Valid rs gs at hvalid
          rcases hvalid with ⟨hg, htail⟩
          intro g' hg'
          simp only [List.mem_cons] at hg'
          rcases hg' with rfl | hg'
          · exact lt_of_lt_of_le hg (hmax r (by simp))
          · exact ih gs htail (by
              intro d hd
              exact hmax d (by simp [hd])) g' hg'
theorem basisMomentBlockDigit_lt_three (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) :
    ∀ d ∈ β.1, d < 3 :=
  valid_digits_lt_three _ _ ((mem_digitBox_iff _ _).mp β.2)
    (basisMomentBlockRadices_le_three es h)
theorem basisMomentIndex_decomposition (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (γ : BasisMomentIndex es h) :
    γ.1 = digitAdd (chainIndex es h (basisMomentLocalColumn es h hh γ).val)
      (basisMomentOffset es h (basisMomentBlockIndexOf es h hh γ)) := by
  have hv := basisMomentSplit_valid es h hh γ
  have hlen : γ.1.length = (chainRadices es h).length := by
    calc
      γ.1.length = (basisMomentRadices es h).length :=
        valid_length_eq _ _ ((mem_digitBox_iff _ _).mp γ.2)
      _ = (chainRadices es h).length := by
        rw [basisMomentRadices_length, chainRadices_length]
  have hsplit := splitMomentDigits_identity (chainRadices es h) γ.1 hlen
  change digitAdd (basisMomentLocalDigits es h γ)
      (List.zipWith (· * ·) (chainRadices es h) (basisMomentBlockDigits es h γ)) = γ.1 at hsplit
  have hindex : chainIndex es h (basisMomentLocalColumn es h hh γ).val =
      basisMomentLocalDigits es h γ := by
    rw [chainIndex_eq_digits es h _ (by omega) (basisMomentLocalColumn es h hh γ).isLt]
    exact MixedRadix.digits_encode _ _ hv.1
  rw [← hindex] at hsplit
  simpa [basisMomentOffset, basisMomentBlockIndexOf] using hsplit.symm
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic Hensel
open scoped BigOperators
universe u
abbrev BasisSeedInput (es : List ℕ) :=
  Fin (2 ^ es.sum) ⊕ (Fin es.length × Fin (2 ^ es.sum))
def basisMomentBlockDigit (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) (i : Fin (es.length + 1)) : ℕ :=
  β.1[i.val]'(by
    rw [digitBox_length _ _ β.2, basisMomentBlockRadices_length]
    exact i.isLt)
theorem basisMomentBlockDigit_lt (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) (i : Fin (es.length + 1)) :
    basisMomentBlockDigit es h β i < 3 :=
  basisMomentBlockDigit_lt_three es h β _ (List.getElem_mem _)
theorem basisMomentOffset_eq_dyadic_ofFn (es : List ℕ) (h : ℕ)
    (β : BasisMomentBlockIndex es h) :
    basisMomentOffset es h β = List.ofFn (fun i : Fin (es.length + 1) =>
      2 ^ chainExponent es h i * basisMomentBlockDigit es h β i) := by
  rw [basisMomentOffset_eq_ofFn]
  congr 1
  funext i
  have hi : i.val < (chainExponents es h).length := by
    rw [chainExponents_length]
    exact i.isLt
  simp only [chainExponent, basisMomentBlockDigit,
    List.getElem?_eq_getElem hi, Option.getD_some]
def basisSeedTargetInput (es : List ℕ) (i : Fin (es.length + 1)) :
    Circuit (BasisSeedInput es) (Fin (2 ^ es.sum) ⊕ Fin (2 ^ es.sum)) :=
  Circuit.partialWire <| Sum.elim
    (fun j => some (.inl j))
    (fun j => Fin.lastCases none (fun k => some (.inr (k, j))) i)
noncomputable def basisSeedTargetCircuit (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) (i : Fin (es.length + 1)) :
    Circuit (BasisSeedInput es) (Block (2 ^ es.sum) L) :=
  .comp (basisSeedTargetInput es i)
    (deformedTargetCircuit (2 ^ es.sum) L (basisSeedWeight es h i)
      (basisSeedWeight_le es h hh.le i))
noncomputable def basisSeedDyadicInput (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    Circuit (BasisSeedInput es)
      ((Fin (2 ^ es.sum) ⊕ (Fin (es.length + 1) × Fin (2 ^ es.sum))) × Fin L) :=
  .comp
    (.pair
      (Circuit.partialWire fun p : Fin (2 ^ es.sum) × Fin L =>
        if p.2.val = 0 then some (Sum.inl p.1) else none)
      (.bundle (basisSeedTargetCircuit L es h hh)))
    (.wire fun p => match p.1 with
      | .inl i => .inl (i, p.2)
      | .inr (i, j) => .inr (i, (j, p.2)))
noncomputable def basisMomentSeedCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (β : BasisMomentBlockIndex es h) :
    Circuit (BasisSeedInput es) (Block (2 ^ es.sum) L) :=
  .comp (basisSeedDyadicInput L es h hh)
    (truncatedLift.{u} L (dyadicProductCircuit (TruncatedRing R L)
      (2 ^ es.sum) (es.length + 1) (chainExponent es h)
      (basisMomentBlockDigit es h β)))
theorem basisSeedTargetCircuit_cost_le (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) (i : Fin (es.length + 1)) :
    (basisSeedTargetCircuit L es h hh i).cost ≤ 2 ^ es.sum := by
  simp only [basisSeedTargetCircuit, Circuit.comp_cost, basisSeedTargetInput,
    Circuit.partialWire_cost, Nat.zero_add]
  exact deformedTargetCircuit_cost_le _ _ _ _
theorem basisSeedDyadicInput_cost_le (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    (basisSeedDyadicInput L es h hh).cost ≤ (es.length + 1) * 2 ^ es.sum := by
  classical
  simp only [basisSeedDyadicInput, Circuit.comp_cost, Circuit.pair_cost,
    Circuit.partialWire_cost, Circuit.wire_cost, Nat.zero_add, Nat.add_zero,
    Circuit.bundle_cost]
  calc
    _ ≤ ∑ _i : Fin (es.length + 1), 2 ^ es.sum :=
      Finset.sum_le_sum fun i _ => basisSeedTargetCircuit_cost_le L es h hh i
    _ = _ := by simp
theorem basisSeedTargetCircuit_constantBits_le (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) (i : Fin (es.length + 1)) :
    (basisSeedTargetCircuit L es h hh i).constantBits ≤ 2 * 2 ^ es.sum * L := by
  simp only [basisSeedTargetCircuit, Circuit.comp_constantBits, basisSeedTargetInput,
    Circuit.partialWire_constantBits, Nat.zero_add]
  exact deformedTargetCircuit_constantBits_le _ _ _ _ (by positivity)
theorem basisSeedDyadicInput_constantBits_le (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    (basisSeedDyadicInput L es h hh).constantBits ≤
      (es.length + 1) * (2 * 2 ^ es.sum * L) := by
  classical
  simp only [basisSeedDyadicInput, Circuit.comp_constantBits, Circuit.constantBits,
    Circuit.partialWire_constantBits, Nat.zero_add, Nat.add_zero]
  calc
    _ ≤ ∑ _i : Fin (es.length + 1), 2 * 2 ^ es.sum * L :=
      Finset.sum_le_sum fun i _ => basisSeedTargetCircuit_constantBits_le L es h hh i
    _ = _ := by simp
theorem basisMomentSeedCircuit_constantBits_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (β : BasisMomentBlockIndex es h) :
    (basisMomentSeedCircuit R L es h hh β).constantBits ≤
      (es.length + 1) * (2 * 2 ^ es.sum * L) +
        (dyadicProductCircuit (TruncatedRing R L) (2 ^ es.sum) (es.length + 1)
          (chainExponent es h) (basisMomentBlockDigit es h β)).constantBits +
        (fastMultiplier.{u} L).circuit.constantBits *
          (dyadicProductCircuit (TruncatedRing R L) (2 ^ es.sum) (es.length + 1)
            (chainExponent es h) (basisMomentBlockDigit es h β)).multiplications := by
  rw [basisMomentSeedCircuit, Circuit.comp_constantBits, truncatedLift_constantBits]
  rw [Nat.add_assoc]
  exact Nat.add_le_add_right (basisSeedDyadicInput_constantBits_le L es h hh) _
theorem basisMomentSeedCircuit_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (β : BasisMomentBlockIndex es h) :
    (basisMomentSeedCircuit R L es h hh β).cost ≤
      (es.length + 1) * 2 ^ es.sum +
        (L + (fastMultiplier.{u} L).cost) *
          ((fastSeriesInverse.{u} (2 ^ es.sum)).cost +
            (es.sum + 2 * (es.length + 1)) *
              (3 * (fastFullMultiplier.{u} (2 ^ es.sum)).cost + 2 * 2 ^ es.sum)) := by
  rw [basisMomentSeedCircuit, Circuit.comp_cost]
  apply Nat.add_le_add (basisSeedDyadicInput_cost_le L es h hh)
  refine (truncatedLift_cost_le L _).trans ?_
  apply Nat.mul_le_mul_left
  have hc := dyadicProductCircuit_cost_le (TruncatedRing R L) (2 ^ es.sum)
    (es.length + 1) (chainExponent es h) (basisMomentBlockDigit es h β)
  have hnum : es.sum + (es.length + 1) + (es.length + 1) =
      es.sum + 2 * (es.length + 1) := by omega
  simpa only [Finset.sum_add_distrib, sum_chainExponent es h hh.le,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_one, hnum] using hc
theorem basisSeedTargetInput_eval {R : Type u} [CommRing R]
    (es : List ℕ) (i : Fin (es.length + 1))
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length × Fin (2 ^ es.sum) → R) :
    (basisSeedTargetInput es i).eval (Sum.elim a b) =
      Sum.elim a (fun j => Fin.lastCases 0 (fun k => b (k, j)) i) := by
  funext j
  cases j with
  | inl j => simp [basisSeedTargetInput]
  | inr j =>
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [basisSeedTargetInput]
theorem basisSeedTargetCircuit_correct {R : Type u} [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length × Fin (2 ^ es.sum) → R)
    (i : Fin (es.length + 1)) (j : Fin (2 ^ es.sum)) :
    toTruncated (fun t : Fin L =>
      (basisSeedTargetCircuit L es h hh i).eval (Sum.elim a b) (j, t)) =
      (basisSeedTarget L es (fun k => vectorPolynomial (2 ^ es.sum) (fun l => b (k, l)))
        h i %ₘ monicPolynomial (2 ^ es.sum)
          (fun k => algebraMap R (TruncatedRing R L) (a k))).coeff j.val := by
  classical
  simp only [basisSeedTargetCircuit, Circuit.eval_comp_function, basisSeedTargetInput_eval]
  rw [deformedTargetCircuit_correct (2 ^ es.sum) L _ (by positivity)]
  congr 2
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have hz : vectorPolynomial (2 ^ es.sum) (fun _ : Fin (2 ^ es.sum) => (0 : R)) = 0 :=
      Polynomial.ofFn_zero (2 ^ es.sum)
    simp [basisSeedWeight, basisSeedTarget, productTarget, hz]
  · simp [basisSeedWeight, basisSeedTarget]
theorem basisSeedDyadicInput_correct {R : Type u} [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length × Fin (2 ^ es.sum) → R)
    (k : Fin (2 ^ es.sum) ⊕ (Fin (es.length + 1) × Fin (2 ^ es.sum))) :
    toTruncated (fun t : Fin L =>
      (basisSeedDyadicInput L es h hh).eval (Sum.elim a b) (k, t)) =
      Sum.elim (fun i => algebraMap R (TruncatedRing R L) (a i))
        (fun ij =>
          (basisSeedTarget L es
            (fun i => vectorPolynomial (2 ^ es.sum) (fun j => b (i, j))) h ij.1 %ₘ
              monicPolynomial (2 ^ es.sum)
                (fun i => algebraMap R (TruncatedRing R L) (a i))).coeff ij.2.val) k := by
  cases k with
  | inl i =>
      have hv : (fun t : Fin L =>
          (basisSeedDyadicInput L es h hh).eval (Sum.elim a b) (.inl i, t)) =
          (fun t : Fin L => if t.val = 0 then a i else 0) := by
        funext t
        by_cases ht : t.val = 0 <;> simp [basisSeedDyadicInput, ht]
      rw [hv]
      exact toTruncated_constant (a i)
  | inr ij =>
      simpa [basisSeedDyadicInput] using
        basisSeedTargetCircuit_correct L es h hh a b ij.1 ij.2
theorem basisMomentSeedCircuit_lift {R : Type u} [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (β : BasisMomentBlockIndex es h)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length × Fin (2 ^ es.sum) → R) :
    quotientBlock ((basisMomentSeedCircuit R L es h hh β).eval (Sum.elim a b)) =
      (dyadicProductCircuit (TruncatedRing R L) (2 ^ es.sum) (es.length + 1)
        (chainExponent es h) (basisMomentBlockDigit es h β)).eval
        (Sum.elim (fun i => algebraMap R (TruncatedRing R L) (a i))
          (fun ij =>
            (basisSeedTarget L es
              (fun i => vectorPolynomial (2 ^ es.sum) (fun j => b (i, j))) h ij.1 %ₘ
                monicPolynomial (2 ^ es.sum)
                  (fun i => algebraMap R (TruncatedRing R L) (a i))).coeff ij.2.val)) := by
  funext i
  change toTruncated (fun t : Fin L =>
    (basisMomentSeedCircuit R L es h hh β).eval (Sum.elim a b) (i, t)) = _
  simp only [basisMomentSeedCircuit, Circuit.eval_comp_function]
  rw [Circuit.truncatedLift_correct]
  congr 1
  funext k
  exact basisSeedDyadicInput_correct L es h hh a b k
theorem basisMomentSeedCircuit_correct {R : Type u} [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (β : BasisMomentBlockIndex es h)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length × Fin (2 ^ es.sum) → R) :
    quotientBlock ((basisMomentSeedCircuit R L es h hh β).eval (Sum.elim a b)) =
      basisMomentSeed (2 ^ es.sum) L a es
        (fun i => vectorPolynomial (2 ^ es.sum) (fun j => b (i, j))) h
        (basisMomentOffset es h β) := by
  let aT : Fin (2 ^ es.sum) → TruncatedRing R L :=
    fun i => algebraMap R (TruncatedRing R L) (a i)
  let p := listPowerProduct
    (chainTargets (deformedBlocks L 1 es
      (fun i => vectorPolynomial (2 ^ es.sum) (fun j => b (i, j)))) h)
    (basisMomentOffset es h β)
  let out := quotientBlock ((basisMomentSeedCircuit R L es h hh β).eval (Sum.elim a b))
  have hclass : AdjoinRoot.mk (monicPolynomial (2 ^ es.sum) aT)
      (vectorPolynomial (2 ^ es.sum) out) =
      AdjoinRoot.mk (monicPolynomial (2 ^ es.sum) aT) p := by
    dsimp only [out, p, aT]
    rw [basisMomentSeedCircuit_lift, dyadicProductCircuit_correct _ _ (by positivity)]
    · simp only [vectorPolynomial_remainder, mk_modByMonic]
      rw [chainTargets_eq_ofFn, basisMomentOffset_eq_dyadic_ofFn, listPowerProduct_ofFn,
        map_prod]
      simp only [map_pow]
    · exact basisMomentBlockDigit_lt es h β
  have hpoly : vectorPolynomial (2 ^ es.sum) out = p %ₘ monicPolynomial (2 ^ es.sum) aT := by
    nontriviality TruncatedRing R L
    have hdecode := congrArg
      (AdjoinRoot.modByMonicHom (monicPolynomial_monic (2 ^ es.sum) aT)) hclass
    simp only [AdjoinRoot.modByMonicHom_mk] at hdecode
    rw [(Polynomial.modByMonic_eq_self_iff (monicPolynomial_monic (2 ^ es.sum) aT)).2
      (by rw [monicPolynomial_degree]; exact Polynomial.ofFn_degree_lt out)] at hdecode
    exact hdecode
  funext i
  have hc := congrArg (fun q => Polynomial.coeff q i.val) hpoly
  rw [vectorPolynomial_coeff_of_lt _ _ _ i.isLt] at hc
  exact hc
end AlmostLinear
end


