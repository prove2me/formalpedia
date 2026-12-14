-- Prove2me | Definitions.hex_86.hex_8e.Def_DSubmissionMultiscaleCover
-- name    : DSubmissionMultiscaleCover
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:11:34.622893+00:00
-- url     : https://prove2.me/theorems/868e1194-7d4a-520b-ab56-161765926c0c
-- title:
--   D module Submission.Multiscale.Cover
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib

set_option autoImplicit false

/-! # Greedy covers, the two local banks, and their incidence counts

`greedy` repeatedly takes the first candidate that covers the most remaining
items. If every item is covered by at least a fraction `num/den` of the
candidates, every round removes at least that fraction of what remains, so
`den · (log₂ n + 1) / num + 1` rounds suffice for `n` items.

Two instances feed the multiscale cover of one block of `n` positions with
`r`-bit letters:

* form tuples: one nonzero linear form per position; a difference word with
  support `D` is covered when every form evaluates to one on its letter.
  Each item is covered by at least a `2^-|D|` fraction.
* flips: a string in `F₂^n`; an item `(κ, D)` is covered when `κ + φ` vanishes
  on `D` and has exactly `⌊(n-|D|)/2⌋` zeros off `D`. Each item is covered by at
  least a `2^-|D| / (n+1)` fraction.

The counting lemmas bound the eligible block states and leaf branchings, the
numbers `6·(17/8)^n` and `3^n` of the multiscale balanced-cover note. -/

namespace Multiscale.Cover
open Finset

section Greedy
variable {α ι : Type} [DecidableEq α]

/-- Number of the given items covered by a candidate. -/
def gain (covers : ι → α → Bool) (items : List α) (c : ι) : ℕ :=
  (items.filter (covers c)).length

/-- The first candidate of maximal gain. -/
def best (covers : ι → α → Bool) (cands : List ι) (items : List α) : Option ι :=
  cands.foldl (fun acc c => match acc with
    | none => some c
    | some b => if gain covers items b < gain covers items c then some c else some b) none

/-- Greedy cover with fuel: stop when no items remain or no candidate gains. -/
def greedy (covers : ι → α → Bool) (cands : List ι) : ℕ → List α → List ι
  | 0, _ => []
  | fuel + 1, items =>
    if items = [] then [] else
    match best covers cands items with
    | none => []
    | some c =>
      if gain covers items c = 0 then [] else
      c :: greedy covers cands fuel (items.filter fun x => !covers c x)

/-- Every item is covered by at least `num/den` of the candidates. -/
def Dense (covers : ι → α → Bool) (cands : List ι) (items : List α) (num den : ℕ) : Prop :=
  ∀ x ∈ items, num * cands.length ≤ den * (cands.filter fun c => covers c x).length

omit [DecidableEq α] in
theorem best_fold (covers : ι → α → Bool) (items : List α) :
    ∀ (l : List ι) (b : ι), ∃ c, l.foldl (fun acc c => match acc with
      | none => some c
      | some b => if gain covers items b < gain covers items c then some c else some b)
        (some b) = some c ∧ (c = b ∨ c ∈ l) ∧ gain covers items b ≤ gain covers items c ∧
        ∀ c' ∈ l, gain covers items c' ≤ gain covers items c := by
  intro l
  induction l with
  | nil => intro b; exact ⟨b, rfl, Or.inl rfl, le_rfl, by simp⟩
  | cons a l ih =>
    intro b
    simp only [List.foldl_cons]
    by_cases hab : gain covers items b < gain covers items a
    · simp only [hab, ↓reduceIte]
      obtain ⟨c, hc, hmem, hle, hall⟩ := ih a
      refine ⟨c, hc, ?_, by omega, ?_⟩
      · rcases hmem with h | h
        · exact Or.inr (by simp [h])
        · exact Or.inr (by simp [h])
      · intro c' hc'
        rcases List.mem_cons.mp hc' with h | h
        · subst h; exact hle
        · exact hall c' h
    · simp only [hab, ↓reduceIte]
      obtain ⟨c, hc, hmem, hle, hall⟩ := ih b
      refine ⟨c, hc, ?_, hle, ?_⟩
      · rcases hmem with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · intro c' hc'
        rcases List.mem_cons.mp hc' with h | h
        · subst h; omega
        · exact hall c' h

omit [DecidableEq α] in
theorem best_spec (covers : ι → α → Bool) (cands : List ι) (items : List α)
    (hc : cands ≠ []) : ∃ c, best covers cands items = some c ∧ c ∈ cands ∧
      ∀ c' ∈ cands, gain covers items c' ≤ gain covers items c := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc
  obtain ⟨c, hc, hmem, hle, hall⟩ := best_fold covers items l a
  refine ⟨c, ?_, ?_, ?_⟩
  · simp only [best, List.foldl_cons]; exact hc
  · rcases hmem with h | h
    · simp [h]
    · simp [h]
  · intro c' hc'
    rcases List.mem_cons.mp hc' with h | h
    · subst h; exact hle
    · exact hall c' h

omit [DecidableEq α] in
theorem best_mem (covers : ι → α → Bool) (cands : List ι) (items : List α) (c : ι)
    (h : best covers cands items = some c) : c ∈ cands := by
  cases cands with
  | nil => simp [best] at h
  | cons a l =>
    obtain ⟨c', hc', hmem, -⟩ := best_spec covers (a :: l) items (by simp)
    rw [h] at hc'; cases hc'; exact hmem

omit [DecidableEq α] in
theorem len_filter_eq_sum (l : List ι) (p : ι → Bool) :
    (l.filter p).length = (l.map fun c => if p c then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]; omega

omit [DecidableEq α] in
theorem sum_le_len_mul (l : List ι) (f : ι → ℕ) (g : ℕ) (h : ∀ c ∈ l, f c ≤ g) :
    (l.map f).sum ≤ l.length * g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih (fun c hc => h c (by simp [hc]))
    have := h a (by simp)
    nlinarith

omit [DecidableEq α] in
theorem double_count (covers : ι → α → Bool) (cands : List ι) (num den : ℕ) :
    ∀ items : List α, Dense covers cands items num den →
      num * cands.length * items.length ≤ den * (cands.map (gain covers items)).sum := by
  intro items
  induction items with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    have hsplit : (cands.map (gain covers (x :: xs))).sum =
        (cands.filter fun c => covers c x).length + (cands.map (gain covers xs)).sum := by
      rw [len_filter_eq_sum, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro c _
      by_cases hc : covers c x <;> simp [gain, hc]; omega
    rw [hsplit, List.length_cons]
    nlinarith

omit [DecidableEq α] in
theorem best_gain (covers : ι → α → Bool) (cands : List ι) (items : List α) (num den : ℕ)
    (hd : Dense covers cands items num den) (c : ι) (hcm : c ∈ cands)
    (hmax : ∀ c' ∈ cands, gain covers items c' ≤ gain covers items c) :
    num * items.length ≤ den * gain covers items c := by
  have h1 := double_count covers cands num den items hd
  have h2 := sum_le_len_mul cands (gain covers items) _ hmax
  have hpos : 0 < cands.length := List.length_pos_of_mem hcm
  have : cands.length * (num * items.length) ≤ cands.length * (den * gain covers items c) := by
    calc cands.length * (num * items.length) = num * cands.length * items.length := by ring
      _ ≤ den * (cands.map (gain covers items)).sum := h1
      _ ≤ den * (cands.length * gain covers items c) := Nat.mul_le_mul_left _ h2
      _ = cands.length * (den * gain covers items c) := by ring
  exact Nat.le_of_mul_le_mul_left this hpos

omit [DecidableEq α] in
theorem greedy_covers_aux (covers : ι → α → Bool) (cands : List ι) (num den : ℕ)
    (hnum : 0 < num) (hc : cands ≠ []) :
    ∀ (fuel : ℕ) (items : List α), Dense covers cands items num den →
      items.length * (den - num) ^ fuel < den ^ fuel →
      ∀ x ∈ items, ∃ c ∈ greedy covers cands fuel items, covers c x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro items _ hlt x hx
    have : items.length = 0 := by simpa using hlt
    simp_all
  | succ fuel ih =>
    intro items hd hlt x hx
    have hne : items ≠ [] := List.ne_nil_of_mem hx
    obtain ⟨c, hbest, hcm, hmax⟩ := best_spec covers cands items hc
    have hg := best_gain covers cands items num den hd c hcm hmax
    have hm : 0 < items.length := List.length_pos_of_mem hx
    have hg0 : gain covers items c ≠ 0 := by
      intro h0; rw [h0, Nat.mul_zero] at hg; have := Nat.mul_pos hnum hm; omega
    have hgr : greedy covers cands (fuel + 1) items =
        c :: greedy covers cands fuel (items.filter fun x => !covers c x) := by
      simp [greedy, hne, hbest, hg0]
    rw [hgr]
    by_cases hcx : covers c x = true
    · exact ⟨c, by simp, hcx⟩
    · have hx' : x ∈ items.filter fun x => !covers c x := by simp [hx, hcx]
      have hd' : Dense covers cands (items.filter fun x => !covers c x) num den :=
        fun y hy => hd y (List.mem_filter.mp hy).1
      have hlen : (items.filter fun x => !covers c x).length = items.length - gain covers items c := by
        have := List.length_eq_length_filter_add (l := items) (covers c)
        unfold gain; omega
      have hlt' : (items.filter fun x => !covers c x).length * (den - num) ^ fuel < den ^ fuel := by
        rw [hlen]
        set m := items.length
        set g := gain covers items c
        have hmd : (m - g) * den ≤ m * (den - num) := by
          rw [Nat.sub_mul, Nat.mul_sub]
          have : num * m ≤ den * g := hg
          have e1 : m * num = num * m := by ring
          have e2 : g * den = den * g := by ring
          omega
        have hd0 : 0 < den := by
          rcases Nat.eq_zero_or_pos den with h | h
          · rw [h, Nat.zero_mul] at hg; have := Nat.mul_pos hnum hm; omega
          · exact h
        have : (m - g) * (den - num) ^ fuel * den < den ^ fuel * den := by
          calc (m - g) * (den - num) ^ fuel * den = (m - g) * den * (den - num) ^ fuel := by ring
            _ ≤ m * (den - num) * (den - num) ^ fuel := Nat.mul_le_mul_right _ hmd
            _ = m * (den - num) ^ (fuel + 1) := by ring
            _ < den ^ (fuel + 1) := hlt
            _ = den ^ fuel * den := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      obtain ⟨c', hc', hcx'⟩ := ih _ hd' hlt' x hx'
      exact ⟨c', List.mem_cons_of_mem _ hc', hcx'⟩

theorem fuel_bound (n num den : ℕ) (hnum : 0 < num) (hle : num ≤ den) :
    n * (den - num) ^ (den * (Nat.log 2 n + 1) / num + 1) <
      den ^ (den * (Nat.log 2 n + 1) / num + 1) := by
  set L := Nat.log 2 n
  set K := den * (L + 1) / num + 1
  have hd0 : 0 < den := lt_of_lt_of_le hnum hle
  have hK : den * (L + 1) < K * num := by
    have := Nat.lt_div_mul_add (a := den * (L + 1)) hnum
    simp only [K]; nlinarith
  have hn : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hdR : (0 : ℝ) < den := by exact_mod_cast hd0
  have hnumR : (0 : ℝ) < num := by exact_mod_cast hnum
  have hKR : (den : ℝ) * (L + 1) < K * num := by exact_mod_cast hK
  have hnR : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hn
  -- q ≤ den * exp(-num/den)
  set p : ℝ := num / den
  have hq : ((den - num : ℕ) : ℝ) ≤ den * Real.exp (-p) := by
    rw [Nat.cast_sub hle]
    have := Real.add_one_le_exp (-p)
    have hp : (den : ℝ) * p = num := by simp only [p]; field_simp
    nlinarith
  have hq0 : (0 : ℝ) ≤ ((den - num : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow : ((den - num : ℕ) : ℝ) ^ K ≤ (den : ℝ) ^ K * Real.exp (-(K * p)) := by
    calc ((den - num : ℕ) : ℝ) ^ K ≤ (den * Real.exp (-p)) ^ K := pow_le_pow_left₀ hq0 hq K
      _ = (den : ℝ) ^ K * Real.exp (-(K * p)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hKp : (L : ℝ) + 1 < K * p := by
    simp only [p]; rw [mul_div_assoc', lt_div_iff₀ hdR]; linarith
  have h2e : (2 : ℝ) ^ (L + 1) ≤ Real.exp ((L : ℝ) + 1) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    calc (2 : ℝ) ^ (L + 1) ≤ Real.exp 1 ^ (L + 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((L : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hexp : (n : ℝ) * Real.exp (-(K * p)) < 1 := by
    have h1 : Real.exp (-(K * p)) * Real.exp ((L : ℝ) + 1) < 1 := by
      rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith
    have hE : 0 < Real.exp (-(K * p)) := Real.exp_pos _
    calc (n : ℝ) * Real.exp (-(K * p)) ≤ Real.exp ((L : ℝ) + 1) * Real.exp (-(K * p)) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ < 1 := by linarith
  have hdK : (0 : ℝ) < (den : ℝ) ^ K := pow_pos hdR K
  have : (n : ℝ) * ((den - num : ℕ) : ℝ) ^ K < (den : ℝ) ^ K := by
    calc (n : ℝ) * ((den - num : ℕ) : ℝ) ^ K ≤ n * ((den : ℝ) ^ K * Real.exp (-(K * p))) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (den : ℝ) ^ K * (n * Real.exp (-(K * p))) := by ring
      _ < (den : ℝ) ^ K * 1 := mul_lt_mul_of_pos_left hexp hdK
      _ = (den : ℝ) ^ K := mul_one _
  exact_mod_cast this

/-- The greedy cover covers every item. The hypothesis `cands ≠ []` is needed: with no
candidates `Dense` holds vacuously but nothing is covered (see the example below). -/
theorem greedy_covers (covers : ι → α → Bool) (cands : List ι) (items : List α)
    (num den : ℕ) (hnum : 0 < num) (hcands : cands ≠ []) (h : Dense covers cands items num den) :
    ∀ x ∈ items, ∃ c ∈ greedy covers cands (den * (Nat.log 2 items.length + 1) / num + 1) items,
      covers c x = true := by
  intro x hx
  have hle : num ≤ den := by
    have h1 := h x hx
    have h2 : (cands.filter fun c => covers c x).length ≤ cands.length := List.length_filter_le _ _
    have hpos : 0 < cands.length := List.length_pos_iff.mpr hcands
    by_contra hlt
    rw [not_le] at hlt
    have : den * (cands.filter fun c => covers c x).length < num * cands.length :=
      calc den * (cands.filter fun c => covers c x).length ≤ den * cands.length :=
            Nat.mul_le_mul_left _ h2
        _ < num * cands.length := Nat.mul_lt_mul_of_pos_right hlt hpos
    omega
  exact greedy_covers_aux covers cands num den hnum hcands _ items h
    (fuel_bound _ num den hnum hle) x hx

/-- The greedy cover is short. -/
theorem greedy_length (covers : ι → α → Bool) (cands : List ι) (fuel : ℕ) (items : List α) :
    (greedy covers cands fuel items).length ≤ fuel := by
  induction fuel generalizing items with
  | zero => simp [greedy]
  | succ fuel ih =>
    simp only [greedy]
    split_ifs
    · simp
    · split
      · simp
      · split_ifs
        · simp
        · simpa using ih _

/-- Every member of the greedy cover is a candidate. -/
theorem greedy_mem (covers : ι → α → Bool) (cands : List ι) (fuel : ℕ) (items : List α) :
    ∀ c ∈ greedy covers cands fuel items, c ∈ cands := by
  induction fuel generalizing items with
  | zero => simp [greedy]
  | succ fuel ih =>
    simp only [greedy]
    split_ifs
    · simp
    · split
      · simp
      · rename_i c hb
        split_ifs
        · simp
        · intro c' hc'
          rcases List.mem_cons.mp hc' with h | h
          · subst h; exact best_mem covers cands items _ hb
          · exact ih _ c' h

/-- Without `cands ≠ []`, `greedy_covers` fails: no candidates, one item. -/
example : ¬ (∀ (covers : Unit → Unit → Bool) (cands : List Unit) (items : List Unit)
    (num den : ℕ) (_ : 0 < num) (_ : Dense covers cands items num den),
    ∀ x ∈ items, ∃ c ∈ greedy covers cands (den * (Nat.log 2 items.length + 1) / num + 1) items,
      covers c x = true) := by
  intro H
  obtain ⟨c, hc, -⟩ := H (fun _ _ => true) [] [()] 1 1 one_pos (by simp [Dense]) () (by simp)
  simp [greedy, best] at hc

end Greedy

/-! ## The form-tuple instance -/

section Forms
variable {n r : ℕ}

abbrev Letter (r : ℕ) := Fin r → ZMod 2
def dot {r : ℕ} (x y : Letter r) : ZMod 2 := ∑ i, x i * y i

/-- A form tuple separates a word on its support. -/
def separates (ℓ : Fin n → Letter r) (z : Fin n → Letter r) : Bool :=
  decide (∀ p, z p ≠ 0 → dot (ℓ p) (z p) = 1)

def support (z : Fin n → Letter r) : Finset (Fin n) := univ.filter fun p => z p ≠ 0

/-- Tuples of nonzero forms. -/
def formCands (n r : ℕ) : Finset (Fin n → Letter r) := univ.filter fun ℓ => ∀ p, ℓ p ≠ 0

theorem dot_comm (x y : Letter r) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_add_right (a y e : Letter r) : dot a (y + e) = dot a y + dot a e := by
  simp [dot, mul_add, sum_add_distrib]

theorem letter_add_self (x : Letter r) : x + x = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x i = t
  revert t; decide

theorem zmod2_ne (x c : ZMod 2) : x ≠ c ↔ x = c + 1 := by
  revert x c; decide

theorem card_letter : Fintype.card (Letter r) = 2 ^ r := by
  simp

theorem exists_dot_one {a : Letter r} (ha : a ≠ 0) : ∃ e, dot a e = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    exact ha (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  refine ⟨Pi.single i 1, ?_⟩
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  simp [dot, Pi.single_apply, h1 _ hi]

/-- A nonzero form takes each value on exactly half of the letters. -/
theorem card_dot_eq {a : Letter r} (ha : a ≠ 0) (c : ZMod 2) :
    2 * (univ.filter fun y => dot a y = c).card = 2 ^ r := by
  obtain ⟨e, he⟩ := exists_dot_one ha
  have hbij : (univ.filter fun y => dot a y = c).card =
      (univ.filter fun y => dot a y = c + 1).card := by
    apply card_nbij' (· + e) (· + e)
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      rw [dot_add_right, hy, he]
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      have h2 : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
      rw [dot_add_right, hy, he, h2]
    · intro y _; simp [add_assoc, letter_add_self]
    · intro y _; simp [add_assoc, letter_add_self]
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Letter r)))
    (fun y => dot a y = c)
  simp only [zmod2_ne, card_univ, card_letter] at hsum
  omega

theorem card_dot_eq' {y : Letter r} (hy : y ≠ 0) (c : ZMod 2) :
    2 * (univ.filter fun a => dot a y = c).card = 2 ^ r := by
  simp_rw [dot_comm _ y]; exact card_dot_eq hy c

/-- At least a `2^-|supp z|` fraction of the nonzero form tuples separates `z`. -/
theorem forms_dense (z : Fin n → Letter r) :
    (formCands n r).card ≤
      2 ^ (support z).card * ((formCands n r).filter fun ℓ => separates ℓ z).card := by
  have hA : formCands n r = Fintype.piFinset fun _ => univ.filter (· ≠ (0 : Letter r)) := by
    ext ℓ; simp [formCands, Fintype.mem_piFinset]
  have hB : (formCands n r).filter (fun ℓ => separates ℓ z) =
      Fintype.piFinset fun p => univ.filter fun a => a ≠ 0 ∧ (z p ≠ 0 → dot a (z p) = 1) := by
    ext ℓ; simp [formCands, separates, Fintype.mem_piFinset, forall_and]
  have h2 : 2 ^ (support z).card = ∏ p, if z p ≠ 0 then 2 else 1 := by
    rw [prod_ite]; simp [support]
  rw [hB, hA, Fintype.card_piFinset, Fintype.card_piFinset, h2, ← prod_mul_distrib]
  apply Finset.prod_le_prod (fun p _ => Nat.zero_le _)
  intro p _
  by_cases hz : z p = 0
  · simp [hz]
  · simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte, forall_const]
    calc (univ.filter fun a : Letter r => ¬ a = 0).card ≤ 2 ^ r := by
          rw [← card_letter]; exact card_filter_le _ _
      _ = 2 * (univ.filter fun a => dot a (z p) = 1).card := (card_dot_eq' hz 1).symm
      _ ≤ 2 * (univ.filter fun a => ¬ a = 0 ∧ dot a (z p) = 1).card := by
          apply Nat.mul_le_mul_left
          apply card_le_card
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha ⊢
          refine ⟨?_, ha⟩
          rintro rfl
          simp [dot] at ha

end Forms

/-! ## The flip instance -/

section Flips
variable {n : ℕ}

/-- The balanced number of red common positions. -/
def target (n s : ℕ) : ℕ := (n - s) / 2

/-- A flip `φ` is admissible for the colour signature `κ` and local difference
set `D`: all of `D` red (colour bit zero) and exactly `target n |D|` red
positions off `D`. -/
def admissible (κ φ : Fin n → ZMod 2) (D : Finset (Fin n)) : Bool :=
  decide ((∀ p ∈ D, κ p + φ p = 0) ∧
    ((univ \ D).filter fun p => κ p + φ p = 0).card = target n D.card)

/-- At least a `2^-|D|/(n+1)` fraction of all flips is admissible. -/
theorem flips_dense (κ : Fin n → ZMod 2) (D : Finset (Fin n)) :
    2 ^ n ≤ (n + 1) * 2 ^ D.card * (univ.filter fun φ => admissible κ φ D).card := by
  have hs : D.card ≤ n := by simpa using card_le_univ D
  set N := n - D.card with hN
  have hcard : ((univ : Finset (Fin n)) \ D).card = N := by
    rw [card_sdiff_of_subset (subset_univ D)]; simp [hN]
  have hkk : ∀ a x : ZMod 2, a + (a + x) = x := by decide
  have hlow : N.choose (N / 2) ≤ (univ.filter fun φ => admissible κ φ D).card := by
    have : (powersetCard (N / 2) (univ \ D)).card = N.choose (N / 2) := by
      rw [card_powersetCard, hcard]
    rw [← this]
    apply card_le_card_of_injOn
      (fun T p => κ p + if p ∈ D ∨ p ∈ T then 0 else 1)
    · intro T hT
      simp only [mem_coe, mem_powersetCard] at hT
      obtain ⟨hTsub, hTc⟩ := hT
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, admissible, hkk,
        decide_eq_true_eq]
      refine ⟨fun p hp => by simp [hp], ?_⟩
      have : ((univ \ D).filter fun p => (if p ∈ D ∨ p ∈ T then (0 : ZMod 2) else 1) = 0) = T := by
        ext p
        simp only [mem_filter, mem_sdiff, mem_univ, true_and]
        constructor
        · rintro ⟨hpD, h⟩
          by_contra hpT
          simp [hpD, hpT] at h
        · intro hpT
          have := hTsub hpT
          simp only [mem_sdiff, mem_univ, true_and] at this
          simp [this, hpT]
      rw [this, hTc, target]
    · intro T1 h1 T2 h2 heq
      simp only [mem_coe, mem_powersetCard] at h1 h2
      ext p
      have hp := congrFun heq p
      simp only [add_right_inj] at hp
      by_cases hpD : p ∈ D
      · constructor
        · intro h; have := h1.1 h; simp [hpD] at this
        · intro h; have := h2.1 h; simp [hpD] at this
      · by_cases a1 : p ∈ T1 <;> by_cases a2 : p ∈ T2 <;> simp_all
  have hcb : 2 ^ N ≤ (N + 1) * N.choose (N / 2) := by
    rw [← Nat.sum_range_choose]
    calc ∑ i ∈ range (N + 1), N.choose i ≤ (range (N + 1)).card • N.choose (N / 2) :=
          sum_le_card_nsmul _ _ _ fun i _ => Nat.choose_le_middle i N
      _ = (N + 1) * N.choose (N / 2) := by simp
  calc 2 ^ n = 2 ^ D.card * 2 ^ N := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ D.card * ((N + 1) * N.choose (N / 2)) := Nat.mul_le_mul_left _ hcb
    _ ≤ 2 ^ D.card * ((n + 1) * (univ.filter fun φ => admissible κ φ D).card) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (by omega) hlow
    _ = (n + 1) * 2 ^ D.card * (univ.filter fun φ => admissible κ φ D).card := by ring

end Flips

/-! ## Incidence counts -/

/-- The colour pattern of a block word is uniform when every form is nonzero:
exactly `C(n,t) · 2^(n r - n)` words have `t` red positions. -/
theorem red_count {n r : ℕ} (ℓ : Fin n → Letter r) (φ : Fin n → ZMod 2) (hℓ : ∀ p, ℓ p ≠ 0) (t : ℕ)
    (hr : 1 ≤ r) :
    (univ.filter fun v : Fin n → Letter r =>
        (univ.filter fun p => dot (ℓ p) (v p) + φ p = 0).card = t).card * 2 ^ n =
      n.choose t * 2 ^ (n * r) := by
  -- `hr : 1 ≤ r` is not needed: the nonzero forms already force it unless `n = 0`.
  set R : (Fin n → Letter r) → Finset (Fin n) :=
    fun v => univ.filter fun p => dot (ℓ p) (v p) + φ p = 0 with hR
  rw [card_eq_sum_card_fiberwise (f := R) (t := powersetCard t univ)
    (by intro v hv; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
        simp [mem_powersetCard, hv, R])]
  have hfib : ∀ T ∈ powersetCard t (univ : Finset (Fin n)),
      ((univ.filter fun v : Fin n → Letter r => (R v).card = t).filter fun v => R v = T).card
        * 2 ^ n = 2 ^ (n * r) := by
    intro T hT
    have hTc : T.card = t := (mem_powersetCard.mp hT).2
    have hset : ((univ.filter fun v : Fin n → Letter r => (R v).card = t).filter
        fun v => R v = T) = Fintype.piFinset fun p =>
          univ.filter fun a => (dot (ℓ p) a + φ p = 0 ↔ p ∈ T) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h⟩ p
        rw [← h]; simp [R]
      · intro h
        have hRT : R v = T := by ext p; simp [R, h p]
        exact ⟨by rw [hRT, hTc], hRT⟩
    have hfac : ∀ p, (univ.filter fun a : Letter r => (dot (ℓ p) a + φ p = 0 ↔ p ∈ T)).card * 2
        = 2 ^ r := by
      intro p
      rw [mul_comm]
      have e0 : ∀ x f : ZMod 2, x + f = 0 ↔ x = f := by decide
      have e1 : ∀ x f : ZMod 2, ¬ x + f = 0 ↔ x = f + 1 := by decide
      by_cases hp : p ∈ T
      · simp only [hp, iff_true, e0]; exact card_dot_eq (hℓ p) _
      · simp only [hp, iff_false, e1]; exact card_dot_eq (hℓ p) _
    rw [hset, Fintype.card_piFinset]
    calc (∏ p, (univ.filter fun a : Letter r => (dot (ℓ p) a + φ p = 0 ↔ p ∈ T)).card) * 2 ^ n
        = ∏ p : Fin n, ((univ.filter fun a : Letter r =>
            (dot (ℓ p) a + φ p = 0 ↔ p ∈ T)).card * 2) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ = ∏ _p : Fin n, 2 ^ r := prod_congr rfl fun p _ => hfac p
      _ = 2 ^ (n * r) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [sum_mul, sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem sum_le_range_of_injOn (S : Finset ℕ) (n : ℕ) (u : ℕ → ℕ) (g : ℕ → ℕ)
    (hu : ∀ s ∈ S, u s ≤ n) (hinj : Set.InjOn u S) :
    ∑ s ∈ S, g (u s) ≤ ∑ v ∈ range (n + 1), g v := by
  rw [← Finset.sum_image hinj]
  apply sum_le_sum_of_subset
  intro v hv
  simp only [mem_image] at hv
  obtain ⟨s, hs, rfl⟩ := hv
  simpa [Nat.lt_succ_iff] using hu s hs

theorem sum_pow_choose (a n : ℕ) :
    ∑ v ∈ range (n + 1), a ^ v * n.choose v = (a + 1) ^ n := by
  rw [add_pow]; simp

/-- Source states: `∑_s 4^s C(n, s + target n s) ≤ 6 · 17^n / 4^n`. -/
theorem source_states (n : ℕ) :
    4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + target n s) ≤ 6 * 17 ^ n := by
  set u : ℕ → ℕ := fun s => s + target n s with hu
  have hG : ∀ S ⊆ range (n + 1), (∀ s ∈ S, ∀ s' ∈ S, (n - s) % 2 = (n - s') % 2) →
      ∑ s ∈ S, 16 ^ u s * n.choose (u s) ≤ 17 ^ n := by
    intro S hS hpar
    rw [← sum_pow_choose 16 n]
    apply sum_le_range_of_injOn S n u (fun v => 16 ^ v * n.choose v)
    · intro s hs; have := mem_range.mp (hS hs); simp only [hu, target]; omega
    · intro s hs s' hs' h
      have h1 := mem_range.mp (hS hs); have h2 := mem_range.mp (hS hs')
      have := hpar s hs s' hs'
      simp only [hu, target] at h; omega
  have hpt : ∀ s ∈ range (n + 1), 4 ^ n * (4 ^ s * n.choose (u s)) =
      4 ^ ((n - s) % 2) * (16 ^ u s * n.choose (u s)) := by
    intro s hs
    have := mem_range.mp hs
    have he : n + s = 2 * u s + (n - s) % 2 := by simp only [hu, target]; omega
    rw [← mul_assoc, ← pow_add, he, pow_add, pow_mul]; norm_num; ring
  rw [mul_sum, sum_congr rfl hpt, ← sum_filter_add_sum_filter_not _ (fun s => (n - s) % 2 = 0)]
  have hE : ∑ s ∈ (range (n + 1)).filter (fun s => (n - s) % 2 = 0),
      4 ^ ((n - s) % 2) * (16 ^ u s * n.choose (u s)) ≤ 17 ^ n := by
    rw [sum_congr rfl (fun s hs => by rw [(mem_filter.mp hs).2, pow_zero, one_mul])]
    apply hG _ (filter_subset _ _)
    intro s hs s' hs'; rw [(mem_filter.mp hs).2, (mem_filter.mp hs').2]
  have hO : ∑ s ∈ (range (n + 1)).filter (fun s => ¬ (n - s) % 2 = 0),
      4 ^ ((n - s) % 2) * (16 ^ u s * n.choose (u s)) ≤ 4 * 17 ^ n := by
    rw [sum_congr rfl (fun s hs => by
      rw [show (n - s) % 2 = 1 by have := (mem_filter.mp hs).2; omega, pow_one]), ← mul_sum]
    apply Nat.mul_le_mul_left
    apply hG _ (filter_subset _ _)
    intro s hs s' hs'
    have := (mem_filter.mp hs).2; have := (mem_filter.mp hs').2; omega
  omega

/-- Destination states: `∑_s 4^s C(n, n - target n s) ≤ 6 · 17^n / 4^n`. -/
theorem dest_states (n : ℕ) :
    4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - target n s) ≤ 6 * 17 ^ n := by
  set u : ℕ → ℕ := fun s => n - target n s with hu
  have hG : ∀ S ⊆ range (n + 1), (∀ s ∈ S, ∀ s' ∈ S, (n - s) % 2 = (n - s') % 2) →
      ∑ s ∈ S, 16 ^ u s * n.choose (u s) ≤ 17 ^ n := by
    intro S hS hpar
    rw [← sum_pow_choose 16 n]
    apply sum_le_range_of_injOn S n u (fun v => 16 ^ v * n.choose v)
    · intro s _; simp only [hu, target]; omega
    · intro s hs s' hs' h
      have h1 := mem_range.mp (hS hs); have h2 := mem_range.mp (hS hs')
      have := hpar s hs s' hs'
      simp only [hu, target] at h; omega
  have hpt : ∀ s ∈ range (n + 1), 4 ^ n * (4 ^ s * n.choose (u s)) ≤
      16 ^ u s * n.choose (u s) := by
    intro s hs
    have := mem_range.mp hs
    have he : 2 * u s = n + s + (n - s) % 2 := by simp only [hu, target]; omega
    rw [← mul_assoc, ← pow_add]
    apply Nat.mul_le_mul_right
    calc 4 ^ (n + s) ≤ 4 ^ (n + s + (n - s) % 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 ^ u s := by rw [← he, pow_mul]; norm_num
  rw [mul_sum]
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter_add_sum_filter_not _ (fun s => (n - s) % 2 = 0)]
  have hE := hG ((range (n + 1)).filter (fun s => (n - s) % 2 = 0)) (filter_subset _ _)
    (by intro s hs s' hs'; rw [(mem_filter.mp hs).2, (mem_filter.mp hs').2])
  have hO := hG ((range (n + 1)).filter (fun s => ¬ (n - s) % 2 = 0)) (filter_subset _ _)
    (by intro s hs s' hs'; have := (mem_filter.mp hs).2; have := (mem_filter.mp hs').2; omega)
  omega

/-- Leaf branchings: `∑_s 4^s C(n,s) C(n-s, target n s) ≤ 2^n · 3^n`. -/
theorem leaf_branching (n : ℕ) :
    ∑ s ∈ range (n + 1), 4 ^ s * n.choose s * (n - s).choose (target n s) ≤ 2 ^ n * 3 ^ n := by
  calc ∑ s ∈ range (n + 1), 4 ^ s * n.choose s * (n - s).choose (target n s)
      ≤ ∑ s ∈ range (n + 1), 2 ^ n * (2 ^ s * n.choose s) := by
        apply sum_le_sum
        intro s hs
        have := mem_range.mp hs
        calc 4 ^ s * n.choose s * (n - s).choose (target n s)
            ≤ 4 ^ s * n.choose s * 2 ^ (n - s) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
          _ = 2 ^ n * (2 ^ s * n.choose s) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
              show 2 ^ n = 2 ^ s * 2 ^ (n - s) by rw [← pow_add]; congr 1; omega,
              show 2 * s = s + s by ring, pow_add]
            ring
    _ = 2 ^ n * 3 ^ n := by rw [← mul_sum, sum_pow_choose]

end Multiscale.Cover


