-- Prove2me | solution 1 for Tarlowski2026.base_two_cusick
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T08:59:18.229049+00:00
-- url     : https://prove2.me/submissions/fdc84fc9-94eb-44d5-afba-e4adc3b0696b

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

open Tarlowski2026

open Filter Topology

namespace Cusick10df

/-! ## Finite binary languages and the stopped-walk tail functional -/

def bal (u : List Bool) : ℤ := (u.count true : ℤ) - u.count false

noncomputable def A (D : Finset (List Bool)) (r : ℤ) : ℝ :=
  ∑ u ∈ D, if bal u = r then (1/2 : ℝ) ^ u.length else 0

noncomputable def Tf (D : Finset (List Bool)) (y : ℤ) : ℝ :=
  (if y ≤ 0 then 1 else 0) + (A D (y - 1) - A D y) / 2

def tl (c : Bool) (D : Finset (List Bool)) : Finset (List Bool) :=
  (D.filter (fun u => u.head? = some c)).image List.tail

def S (a : List Bool) : Finset (List Bool) := a.sublists.toFinset

lemma mem_S {a u : List Bool} : u ∈ S a ↔ u.Sublist a := by
  simp [S, List.mem_sublists]

lemma nil_mem_S (a : List Bool) : [] ∈ S a := mem_S.2 (List.nil_sublist _)

lemma mem_tl {c : Bool} {D : Finset (List Bool)} {v : List Bool} :
    v ∈ tl c D ↔ (c :: v) ∈ D := by
  unfold tl
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, hh⟩, rfl⟩
    cases u with
    | nil => simp at hh
    | cons x w =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh; simpa using hu
  · intro h; exact ⟨c :: v, ⟨h, rfl⟩, rfl⟩

lemma bal_cons (c : Bool) (v : List Bool) :
    bal (c :: v) = bal v + (if c then 1 else -1) := by
  cases c <;> simp [bal] <;> ring

lemma sum_head_split (D : Finset (List Bool)) (F : List Bool → ℝ) :
    ∑ u ∈ D, F u = (if [] ∈ D then F [] else 0) + ∑ v ∈ tl false D, F (false :: v)
      + ∑ v ∈ tl true D, F (true :: v) := by
  have himg : ∀ c : Bool, ∑ v ∈ tl c D, F (c :: v) =
      ∑ u ∈ D, if u.head? = some c then F u else 0 := by
    intro c
    unfold tl
    rw [Finset.sum_image, ← Finset.sum_filter]
    · apply Finset.sum_congr rfl
      intro u hu
      simp only [Finset.mem_filter] at hu
      cases u with
      | nil => simp at hu
      | cons x w =>
        have := hu.2; simp only [List.head?_cons, Option.some.injEq] at this
        subst this; rfl
    · intro u hu w hw huw
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hw
      cases u with
      | nil => simp at hu
      | cons x u =>
        cases w with
        | nil => simp at hw
        | cons y w =>
          simp only [List.head?_cons, Option.some.injEq] at hu hw
          simp only [List.tail_cons] at huw
          rw [hu.2, hw.2, huw]
  rw [himg false, himg true]
  have hnil : (if [] ∈ D then F [] else 0) = ∑ u ∈ D, if u = [] then F u else 0 := by
    rw [Finset.sum_ite_eq']
  rw [hnil, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rcases u with _ | ⟨_ | _, _⟩ <;> simp

lemma A_split (D : Finset (List Bool)) (r : ℤ) :
    A D r = (if [] ∈ D then (if r = 0 then 1 else 0) else 0)
      + A (tl false D) (r + 1) / 2 + A (tl true D) (r - 1) / 2 := by
  unfold A
  rw [sum_head_split D]
  congr 1
  · congr 1
    · split_ifs <;> simp_all [bal]
    · rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      rw [bal_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ]
      split_ifs <;> first | omega | ring
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [bal_cons]
    simp only [↓reduceIte, List.length_cons, pow_succ]
    split_ifs <;> first | omega | ring

lemma Tf_split (D : Finset (List Bool)) (h : [] ∈ D) (y : ℤ) :
    Tf D y = Tf (tl false D) (y + 1) / 2 + Tf (tl true D) (y - 1) / 2 := by
  unfold Tf
  rw [A_split D (y - 1), A_split D y]
  simp only [h, ↓reduceIte]
  rw [show y - 1 + 1 = y by ring, show y + 1 - 1 = y by ring, show y - 1 - 1 = y - 2 by ring]
  split_ifs <;> first | omega | ring

lemma tl_false_S_false (a : List Bool) : tl false (S (false :: a)) = S a := by
  ext v; simp [mem_tl, mem_S, List.cons_sublist_cons]

lemma tl_true_S_true (a : List Bool) : tl true (S (true :: a)) = S a := by
  ext v; simp [mem_tl, mem_S, List.cons_sublist_cons]

lemma tl_true_S_false (a : List Bool) : tl true (S (false :: a)) = tl true (S a) := by
  ext v; simp [mem_tl, mem_S, List.sublist_cons_iff]

lemma tl_false_S_true (a : List Bool) : tl false (S (true :: a)) = tl false (S a) := by
  ext v; simp [mem_tl, mem_S, List.sublist_cons_iff]

lemma tl_S_nil (c : Bool) : tl c (S []) = ∅ := by
  ext v; simp [mem_tl, mem_S]

lemma Tf_empty (y : ℤ) : Tf ∅ y = if y ≤ 0 then 1 else 0 := by
  simp [Tf, A]

lemma A_zero_of_bound (D : Finset (List Bool)) (B : ℤ) (hD : ∀ u ∈ D, bal u ≤ B)
    (r : ℤ) (hr : B < r) : A D r = 0 := by
  unfold A
  apply Finset.sum_eq_zero
  intro u hu
  have := hD u hu
  rw [if_neg (by omega)]

lemma bal_le_count (u : List Bool) : bal u ≤ u.count true := by
  unfold bal; omega

lemma Tf_S_zero (a : List Bool) (y : ℤ) (hy : (a.count true : ℤ) + 2 ≤ y) :
    Tf (S a) y = 0 := by
  have hb : ∀ u ∈ S a, bal u ≤ (a.count true : ℤ) := by
    intro u hu
    have h1 := (mem_S.1 hu).count_le true
    have h2 := bal_le_count u
    omega
  unfold Tf
  rw [A_zero_of_bound _ _ hb (y - 1) (by omega), A_zero_of_bound _ _ hb y (by omega),
    if_neg (by omega)]
  ring

lemma Tf_tl0_zero (a : List Bool) (y : ℤ) (hy : (a.count true : ℤ) + 2 ≤ y) :
    Tf (tl false (S a)) y = 0 := by
  have hb : ∀ u ∈ tl false (S a), bal u ≤ (a.count true : ℤ) := by
    intro u hu
    have hs : u.Sublist a := (List.sublist_cons_self false u).trans (mem_S.1 (mem_tl.1 hu))
    have h1 := hs.count_le true
    have h2 := bal_le_count u
    omega
  unfold Tf
  rw [A_zero_of_bound _ _ hb (y - 1) (by omega), A_zero_of_bound _ _ hb y (by omega),
    if_neg (by omega)]
  ring

lemma tl_true_comb (a : List Bool) (j : ℕ) :
    tl true (S (List.replicate j false ++ true :: a)) = S a := by
  induction j with
  | zero => simpa using tl_true_S_true a
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, tl_true_S_false, ih]

lemma comb (a : List Bool) (j : ℕ) (y : ℤ) :
    Tf (S (List.replicate j false ++ true :: a)) y =
      ∑ i ∈ Finset.range (j + 1), (1/2 : ℝ) ^ (i + 1) * Tf (S a) (y + i - 1)
        + (1/2 : ℝ) ^ (j + 1) * Tf (tl false (S a)) (y + j + 1) := by
  induction j generalizing y with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [Tf_split _ (nil_mem_S _), tl_false_S_true, tl_true_S_true]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, add_zero,
      pow_one]
    ring
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, Tf_split _ (nil_mem_S _), tl_false_S_false,
      tl_true_S_false, tl_true_comb, ih (y + 1), Finset.sum_range_succ' _ (j + 1)]
    have e : ∀ i ∈ Finset.range (j + 1),
        (1/2 : ℝ) ^ (i + 1) * Tf (S a) (y + 1 + i - 1) / 2 =
          (1/2 : ℝ) ^ (i + 1 + 1) * Tf (S a) (y + ((i + 1 : ℕ) : ℤ) - 1) := by
      intro i _
      rw [show y + 1 + (i : ℤ) - 1 = y + ((i + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
      ring
    rw [add_div, Finset.sum_div, Finset.sum_congr rfl e]
    rw [show y + 1 + (j : ℤ) + 1 = y + ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring]
    simp only [CharP.cast_eq_zero, add_zero, zero_add, pow_one]
    ring

/-! ## Marked deletion: strict median inequality -/

lemma card_pos_filter (u : List Bool) (b : Bool) :
    ((Finset.range u.length).filter (fun i => u[i]? = some b)).card = u.count b := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
    rw [ih, List.count_cons]
    cases x <;> cases b <;> simp

lemma decomp_of_get (u : List Bool) (i : ℕ) (b : Bool) (h : u[i]? = some b) :
    i < u.length ∧ u = u.take i ++ b :: u.drop (i + 1) ∧
      u.eraseIdx i = u.take i ++ u.drop (i + 1) := by
  have hi : i < u.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  refine ⟨hi, ?_, List.eraseIdx_eq_take_drop_succ _ _⟩
  have hb : u[i] = b := by
    rw [List.getElem?_eq_getElem hi] at h; simpa using h
  conv_lhs => rw [← List.take_append_drop i u]
  rw [List.drop_eq_getElem_cons hi, hb]

lemma median_strict (D : Finset (List Bool))
    (hD : ∀ u ∈ D, ∀ i : ℕ, u.eraseIdx i ∈ D) (hnil : [] ∈ D)
    (q : List Bool) (hq : q ∈ D) (hqb : bal q = -1) (hq1 : (true :: q) ∉ D) :
    1/2 < Tf D 0 := by
  set w : List Bool → ℝ := fun u => (1/2 : ℝ) ^ u.length with hw
  set B := D.filter (fun u => bal u = 0 ∧ u ≠ []) with hB
  set C := D.filter (fun v => bal v = -1) with hC
  have hA0 : A D 0 = 1 + ∑ u ∈ B, w u := by
    unfold A
    rw [hB, Finset.sum_filter]
    have : ∀ u ∈ D, (if bal u = 0 then (1/2 : ℝ) ^ u.length else 0) =
        (if u = [] then 1 else 0) + (if bal u = 0 ∧ u ≠ [] then w u else 0) := by
      intro u _
      by_cases hu : u = []
      · subst hu; simp [bal]
      · simp [hu, hw]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hnil]
  have hA1 : A D (-1) = ∑ v ∈ C, w v := by
    unfold A; rw [hC, Finset.sum_filter]
  -- marked sets
  let P : List Bool → Finset ℕ := fun u => (Finset.range u.length).filter (fun i => u[i]? = some true)
  let R : List Bool → Finset ℕ := fun v => Finset.range (v.length + 1)
  let f : (Σ _ : List Bool, ℕ) → ℝ := fun x => w x.1 / (x.1.count true : ℝ)
  let g : (Σ _ : List Bool, ℕ) → ℝ := fun x => w x.1 / ((x.1.length : ℝ) + 1)
  let φ : (Σ _ : List Bool, ℕ) → (Σ _ : List Bool, ℕ) := fun x => ⟨x.1.eraseIdx x.2, x.2⟩
  have hBcount : ∀ u ∈ B, 1 ≤ u.count true ∧ u.length = 2 * u.count true := by
    intro u hu
    rw [hB, Finset.mem_filter] at hu
    have h1 := List.count_true_add_count_false u
    have h2 := hu.2.1
    unfold bal at h2
    have h3 : u.length ≠ 0 := by
      intro h0; exact hu.2.2 (List.length_eq_zero_iff.1 h0)
    omega
  have hsumB : ∑ u ∈ B, w u = ∑ x ∈ B.sigma P, f x := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [f, Finset.sum_const, nsmul_eq_mul]
    rw [card_pos_filter u true]
    have := (hBcount u hu).1
    have hc : (u.count true : ℝ) ≠ 0 := by positivity
    field_simp
  have hsumC : ∑ v ∈ C, w v = ∑ x ∈ C.sigma R, g x := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro v _
    simp only [g, R, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have hmaps : ∀ x ∈ B.sigma P, φ x ∈ C.sigma R := by
    rintro ⟨u, i⟩ hx
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨huB, hi, hget⟩ := hx
    obtain ⟨_, hdec, hers⟩ := decomp_of_get u i true hget
    have huD : u ∈ D := (Finset.mem_filter.1 huB).1
    have hb0 : bal u = 0 := (Finset.mem_filter.1 huB).2.1
    simp only [φ, Finset.mem_sigma, hC, Finset.mem_filter, R, Finset.mem_range]
    refine ⟨⟨hD u huD i, ?_⟩, ?_⟩
    · rw [hdec] at hb0
      rw [hers]
      unfold bal at hb0 ⊢
      simp [List.count_append] at hb0 ⊢
      omega
    · rw [List.length_eraseIdx_of_lt hi]; omega
  have hinj : Set.InjOn φ (B.sigma P) := by
    rintro ⟨u, i⟩ hx ⟨u', i'⟩ hx' he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, P, Finset.mem_filter,
      Finset.mem_range] at hx hx'
    simp only [φ, Sigma.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    have he2' : i = i' := eq_of_heq he2
    subst he2'
    obtain ⟨hi, hdec, hers⟩ := decomp_of_get u i true hx.2.2
    obtain ⟨hi', hdec', hers'⟩ := decomp_of_get u' i true hx'.2.2
    rw [hers, hers'] at he1
    have hl : (u.take i).length = (u'.take i).length := by
      simp [List.length_take]; omega
    obtain ⟨h1, h2⟩ := List.append_inj he1 hl
    have : u = u' := by rw [hdec, hdec', h1, h2]
    subst this; rfl
  have hfg : ∀ x ∈ B.sigma P, f x = g (φ x) := by
    rintro ⟨u, i⟩ hx
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hc1, hlen⟩ := hBcount u hx.1
    have hi := hx.2.1
    simp only [f, g, φ, hw]
    rw [List.length_eraseIdx_of_lt hi]
    have hc : (u.count true : ℝ) ≠ 0 := by positivity
    obtain ⟨n, hn⟩ : ∃ n, u.length = n + 1 := ⟨u.length - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    have hcast : ((n : ℝ) + 1) = 2 * (u.count true : ℝ) := by
      have : n + 1 = 2 * u.count true := by omega
      exact_mod_cast this
    rw [hcast, pow_succ]
    field_simp
  have hqmem : (⟨q, 0⟩ : Σ _ : List Bool, ℕ) ∈ C.sigma R := by
    simp [hC, R, hq, hqb]
  have hqnot : (⟨q, 0⟩ : Σ _ : List Bool, ℕ) ∉ (B.sigma P).image φ := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨⟨u, i⟩, hx, he⟩ := hm
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_range] at hx
    simp only [φ, Sigma.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    have hi0 : i = 0 := eq_of_heq he2
    subst hi0
    obtain ⟨_, hdec, _⟩ := decomp_of_get u 0 true hx.2.2
    rw [List.eraseIdx_zero] at he1
    have : u = true :: q := by
      rw [hdec, ← he1]; cases u <;> simp
    exact hq1 (this ▸ (Finset.mem_filter.1 hx.1).1)
  have hlt : ∑ x ∈ B.sigma P, f x < ∑ x ∈ C.sigma R, g x := by
    rw [Finset.sum_congr rfl hfg, ← Finset.sum_image hinj]
    apply Finset.sum_lt_sum_of_subset
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hmaps x hx
    · exact hqmem
    · exact hqnot
    · simp only [g, hw]; positivity
    · intro j _ _; simp only [g, hw]; positivity
  unfold Tf
  rw [show (0 : ℤ) - 1 = -1 by norm_num, hA0, hA1, hsumB, hsumC]
  simp only [le_refl, ↓reduceIte]
  linarith

/-! ## The tail family -/

section family

variable (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 2 H)
include hH

lemma H_even (t : ℕ) (x : ℤ) : H (2 * t) x = H t x := by
  have := hH.2.2 t 0 (by norm_num) x
  rw [mul_comm]; simpa using this

lemma H_odd (t : ℕ) (x : ℤ) : H (2 * t + 1) x = H t (x - 1) / 2 + H (t + 1) (x + 1) / 2 := by
  have := hH.2.2 t 1 (by norm_num) x
  rw [mul_comm, this]
  push_cast
  rw [show x + 2 - 1 = x + 1 by ring]
  ring

lemma H_one_vanish (x : ℤ) (hx : 1 < x) : H 1 x = 0 := by
  rw [hH.2.1 x]
  unfold tail1
  have : ∀ j : ℕ, (if x ≤ 1 - ((2 : ℕ) - 1 : ℤ) * j then ((2 : ℕ) - 1 : ℝ) / (2 : ℕ) ^ (j + 1)
      else 0) = 0 := by
    intro j
    rw [if_neg]
    push_cast
    have : (0 : ℤ) ≤ j := by positivity
    omega
  simp only [this, tsum_zero]

lemma H_vanish : ∀ t : ℕ, ∀ x : ℤ, (t : ℤ) < x → H t x = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x hx
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [hH.1 x]; simp at hx; rw [if_neg (by omega)]
      · rw [H_even H hH]
        exact ih s (by omega) x (by push_cast at hx; omega)
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact H_one_vanish H hH x (by simpa using hx)
      · rw [H_odd H hH]
        push_cast at hx
        rw [ih s (by omega) (x - 1) (by omega), ih (s + 1) (by omega) (x + 1) (by push_cast; omega)]
        ring

def G (t : ℕ) (y : ℤ) : ℝ := 2 * H t (y + 1) - H t (y + 2)

omit hH in
lemma G_def (t : ℕ) (y : ℤ) : G H t y = 2 * H t (y + 1) - H t (y + 2) := rfl

lemma G_even (t : ℕ) (y : ℤ) : G H (2 * t) y = G H t y := by
  simp only [G_def, H_even H hH]

lemma G_odd (t : ℕ) (y : ℤ) : G H (2 * t + 1) y = G H t (y - 1) / 2 + G H (t + 1) (y + 1) / 2 := by
  simp only [G_def, H_odd H hH]
  rw [show y + 1 - 1 = y - 1 + 1 by ring, show y + 2 - 1 = y - 1 + 2 by ring,
    show y + 1 + 1 = y + 1 + 1 by ring, show y + 2 + 1 = y + 1 + 2 by ring]
  ring

lemma G_one (y : ℤ) : G H 1 y = if y ≤ 0 then 1 else 0 := by
  have h := hH.2.2 0 1 (by norm_num) (y + 1)
  simp only [zero_mul, zero_add] at h
  push_cast at h
  rw [G_def, h, hH.1]
  rw [show y + 1 - 1 = y by ring, show y + 1 + 2 - 1 = y + 2 by ring]
  ring

lemma H_one_zero : H 1 0 = 3 / 4 := by
  have h0 := H_odd H hH 0 0
  have h1 := H_odd H hH 0 1
  simp only [mul_zero, zero_add] at h0 h1
  rw [hH.1, show (1:ℤ) + 1 = 2 by norm_num, H_one_vanish H hH 2 (by norm_num)] at h1
  rw [hH.1] at h0
  norm_num at h0 h1
  rw [h0, h1]; norm_num

lemma link : ∀ u : ℕ, 1 ≤ u → ∃ a : List Bool,
    (∀ y, G H (u + 1) y = Tf (tl false (S a)) y) ∧ (∀ y, G H u y = Tf (tl true (S a)) y) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    rcases Nat.lt_or_ge u 2 with h2 | h2
    · have : u = 1 := by omega
      subst this
      refine ⟨[], ?_, ?_⟩
      · intro y; rw [tl_S_nil, Tf_empty, show (1 + 1 : ℕ) = 2 * 1 by rfl, G_even H hH, G_one H hH]
      · intro y; rw [tl_S_nil, Tf_empty, G_one H hH]
    · rcases Nat.even_or_odd' u with ⟨v, rfl | rfl⟩
      · obtain ⟨a, ha1, ha2⟩ := ih v (by omega) (by omega)
        refine ⟨false :: a, ?_, ?_⟩
        · intro y
          rw [tl_false_S_false, G_odd H hH, ha1, ha2, Tf_split _ (nil_mem_S a) y]
          ring
        · intro y
          rw [tl_true_S_false, G_even H hH, ha2]
      · obtain ⟨a, ha1, ha2⟩ := ih v (by omega) (by omega)
        refine ⟨true :: a, ?_, ?_⟩
        · intro y
          rw [tl_false_S_true, show 2 * v + 1 + 1 = 2 * (v + 1) by ring, G_even H hH, ha1]
        · intro y
          rw [tl_true_S_true, G_odd H hH, ha1, ha2, Tf_split _ (nil_mem_S a) y]
          ring

omit hH in
lemma H_expand (t n : ℕ) (x : ℤ) :
    H t x = ∑ j ∈ Finset.range n, (1/2 : ℝ) ^ (j + 1) * G H t (x - 1 + j)
      + (1/2 : ℝ) ^ n * H t (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, G_def]
    rw [show x - 1 + (n : ℤ) + 1 = x + n by ring, show x - 1 + (n : ℤ) + 2 = x + ((n + 1 : ℕ) : ℤ) by
      push_cast; ring]
    rw [pow_succ]
    ring

lemma odd_case (u : ℕ) (hu : 1 ≤ u) : 1 / 2 < H (2 * u + 1) 0 := by
  obtain ⟨a, ha1, ha2⟩ := link H hH u hu
  have hG : ∀ y, G H (2 * u + 1) y = Tf (S a) y := by
    intro y
    rw [G_odd H hH, ha1, ha2, Tf_split _ (nil_mem_S a) y]
    ring
  set k := a.count true + 2 with hk
  set m := 2 * u + 2 with hm
  have hexp := H_expand H (2 * u + 1) (k + 1 + m) 0
  rw [H_vanish H hH (2 * u + 1) (0 + ((k + 1 + m : ℕ) : ℤ)) (by push_cast; omega), mul_zero, add_zero,
    Finset.sum_range_add] at hexp
  have hz : ∑ j ∈ Finset.range m, (1/2 : ℝ) ^ (k + 1 + j + 1) *
      G H (2 * u + 1) (0 - 1 + ((k + 1 + j : ℕ) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hG, Tf_S_zero a _ (by push_cast; omega), mul_zero]
  rw [hz, add_zero] at hexp
  have hc := comb a k 0
  rw [Tf_tl0_zero a _ (by omega), mul_zero, add_zero] at hc
  have hsame : H (2 * u + 1) 0 = Tf (S (List.replicate k false ++ true :: a)) 0 := by
    rw [hexp, hc]
    apply Finset.sum_congr rfl
    intro j _
    rw [hG, show (0 : ℤ) - 1 + j = 0 + j - 1 by ring]
  rw [hsame]
  -- the witness q
  set a' := List.replicate k false ++ true :: a with ha'
  set q := List.replicate k false ++ List.replicate (a.count true + 1) true with hq
  have hrep : (List.replicate (a.count true) true).Sublist a := by
    rw [← List.filter_beq]; exact List.filter_sublist
  apply median_strict (S a')
  · intro u hu i; exact mem_S.2 ((List.eraseIdx_sublist u i).trans (mem_S.1 hu))
  · exact nil_mem_S a'
  · show q ∈ S a'
    rw [mem_S, hq, ha']
    apply List.Sublist.append_left
    rw [List.replicate_succ]
    exact hrep.cons_cons true
  · rw [hq]; unfold bal
    simp [List.count_append, List.count_replicate, hk]
  · intro hmem
    have := (mem_S.1 hmem).count_le true
    rw [hq, ha'] at this
    simp [List.count_append, List.count_replicate] at this

theorem main (t : ℕ) (ht : 1 ≤ t) : 1 / 2 < H t 0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · rw [H_even H hH]; exact ih s (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [show 2 * 0 + 1 = 1 by rfl, H_one_zero H hH]; norm_num
      · exact odd_case H hH s hs

end family

end Cusick10df

theorem solution (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 2 H) (t : ℕ) (ht : 1 ≤ t) :
    1 / 2 < H t 0 :=
  Cusick10df.main H hH t ht
