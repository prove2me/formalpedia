-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.condorcet_consistent_not_strategyproof
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:35:35.35138+00:00
-- url     : https://prove2.me/submissions/f1b126d6-66dc-48be-907a-32663171d5ec

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

open Molnar2026SmithRandomBallot

namespace MolnarAux_condorcet_consistent_not_strategyproof

variable {α : Type*} [DecidableEq α]

theorem prefers_mem_left {l : List α} {x y : α} (h : Prefers l x y) : x ∈ l := by
  by_contra hx
  have h1 := List.idxOf_eq_length_iff.mpr hx
  have h2 := List.idxOf_le_length (l := l) (a := y)
  have h3 := h.2
  omega

theorem prefers_asymm {l : List α} {x y : α} (h : Prefers l x y) : ¬ Prefers l y x := by
  intro h'
  have h1 := h.2
  have h2 := h'.2
  omega

theorem prefers_ne {l : List α} {x y : α} (h : Prefers l x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ h.2

theorem prefers_total {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    Prefers l x y ∨ Prefers l y x := by
  have hne : l.idxOf x ≠ l.idxOf y := fun h => hxy ((List.idxOf_inj hx).mp h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr ⟨hx, h⟩

theorem prefers_trans {l : List α} {x y z : α} (h1 : Prefers l x y) (h2 : Prefers l y z) :
    Prefers l x z := ⟨h2.1, lt_trans h1.2 h2.2⟩

theorem support_add_le {n : ℕ} (R : Profile α n) (x y : α) :
    support R x y + support R y x ≤ n := by
  unfold support
  rw [← Finset.card_union_of_disjoint]
  · calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  · rw [Finset.disjoint_filter]
    intro i _ h
    exact prefers_asymm h

theorem support_add_eq {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R) {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : support R x y + support R y x = n := by
  unfold support
  rw [← Finset.card_union_of_disjoint]
  · have : (Finset.univ.filter fun i => Prefers (R i) x y) ∪
        (Finset.univ.filter fun i => Prefers (R i) y x) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hxi : x ∈ R i := by have := (hR i).2; rw [← this] at hx; exact List.mem_toFinset.mp hx
      have hyi : y ∈ R i := by have := (hR i).2; rw [← this] at hy; exact List.mem_toFinset.mp hy
      exact prefers_total hxi hyi hxy
    rw [this]; simp
  · rw [Finset.disjoint_filter]
    intro i _ h
    exact prefers_asymm h

theorem beats_asymm {n : ℕ} {R : Profile α n} {x y : α} (h : Beats R x y) : ¬ Beats R y x :=
  fun h' => lt_asymm h h'

theorem dominant_nested {n : ℕ} (R : Profile α n) {A D₁ D₂ : Finset α} (h₁ : IsDominant R A D₁)
    (h₂ : IsDominant R A D₂) : D₁ ⊆ D₂ ∨ D₂ ⊆ D₁ := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h12, h21⟩ := h
  obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp h12
  obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp h21
  have b1 : Beats R x y := h₁.2.2 x hx1 y (h₂.2.1 hy2) hy1
  have b2 : Beats R y x := h₂.2.2 y hy2 x (h₁.2.1 hx1) hx2
  exact beats_asymm b1 b2

theorem smith_subset_of_dominant {n : ℕ} (R : Profile α n) {A D : Finset α}
    (hD : IsDominant R A D) : smith R A ⊆ D := by
  intro x hx
  rw [smith, Finset.mem_filter] at hx
  exact hx.2 D (Finset.mem_powerset.mpr hD.2.1) hD

theorem smith_subset {n : ℕ} (R : Profile α n) (A : Finset α) : smith R A ⊆ A := by
  intro x hx
  rw [smith, Finset.mem_filter] at hx
  exact hx.1

theorem dominant_self {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    IsDominant R A A :=
  ⟨hA, Finset.Subset.refl _, fun _ _ _ hy hny => absurd hy hny⟩

theorem smith_dominant {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    IsDominant R A (smith R A) := by
  have hne : ((A.powerset).filter (fun D => IsDominant R A D)).Nonempty :=
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), dominant_self R hA⟩⟩
  obtain ⟨D₀, hD₀, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter] at hD₀
  have hle : ∀ D, IsDominant R A D → D₀ ⊆ D := by
    intro D hD
    rcases dominant_nested R hD₀.2 hD with h | h
    · exact h
    · have hc := hmin D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD.2.1, hD⟩)
      rw [Finset.eq_of_subset_of_card_le h hc]
  have heq : smith R A = D₀ := by
    apply Finset.Subset.antisymm (smith_subset_of_dominant R hD₀.2)
    intro x hx
    rw [smith, Finset.mem_filter]
    exact ⟨hD₀.2.2.1 hx, fun D _ hD => hle D hD hx⟩
  rw [heq]
  exact hD₀.2

theorem smith_nonempty {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    (smith R A).Nonempty := (smith_dominant R hA).1

theorem mem_ballot {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R) (i : Fin n)
    {x : α} : x ∈ R i ↔ x ∈ A := by
  rw [← (hR i).2, List.mem_toFinset]

theorem top_mem {l : List α} {S : Finset α} {x : α} (h : top l S = some x) : x ∈ S ∧ x ∈ l := by
  unfold top at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨by simpa using h1, h2⟩

theorem top_exists {l : List α} {S : Finset α} (h : ∃ x ∈ l, x ∈ S) : ∃ y, top l S = some y := by
  unfold top
  obtain ⟨x, hx, hxS⟩ := h
  have : (l.find? (fun x => decide (x ∈ S))).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, hx, by simpa using hxS⟩
  exact Option.isSome_iff_exists.mp this

theorem top_prefers {l : List α} {S : Finset α} {x y : α} (h : top l S = some x) (hy : y ∈ S)
    (hyl : y ∈ l) (hne : y ≠ x) : Prefers l x y := by
  unfold top at h
  obtain ⟨hpx, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.mp h
  have hxas : x ∉ as := fun hm => by
    have := has x hm
    simp at this hpx
    exact this hpx
  have hyas : y ∉ as := fun hm => by
    have := has y hm
    simp at this
    exact this hy
  refine ⟨hyl, ?_⟩
  rw [hl, List.idxOf_append_of_notMem hxas, List.idxOf_append_of_notMem hyas, List.idxOf_cons_self,
    List.idxOf_cons_ne _ (Ne.symm hne)]
  omega

theorem top_eq_some_iff {l : List α} {S : Finset α} {x : α} :
    top l S = some x ↔ x ∈ S ∧ x ∈ l ∧ ∀ y ∈ S, y ∈ l → y ≠ x → Prefers l x y := by
  constructor
  · intro h
    exact ⟨(top_mem h).1, (top_mem h).2, fun y hy hyl hne => top_prefers h hy hyl hne⟩
  · rintro ⟨hxS, hxl, hall⟩
    obtain ⟨z, hz⟩ := top_exists ⟨x, hxl, hxS⟩
    by_cases hzx : z = x
    · rw [hz, hzx]
    · exfalso
      have h1 := top_prefers hz hxS hxl (Ne.symm hzx)
      have h2 := hall z (top_mem hz).1 (top_mem hz).2 hzx
      exact prefers_asymm h1 h2

theorem sum_topCount {n : ℕ} {A : Finset α} {R : Profile α n} (S : Finset α) (hS : S ⊆ A)
    (hex : ∀ i, ∃ y, top (R i) S = some y) : ∑ x ∈ A, topCount R S x = n := by
  unfold topCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin n, ∑ x ∈ A, (if top (R i) S = some x then 1 else 0) = 1 := by
    intro i
    obtain ⟨y, hy⟩ := hex i
    have hyA : y ∈ A := hS (top_mem hy).1
    rw [hy]
    simp [hyA]
  simp [h1]

theorem top_exists_of_profile {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R)
    {S : Finset α} (hS : S ⊆ A) (hne : S.Nonempty) (i : Fin n) : ∃ y, top (R i) S = some y := by
  obtain ⟨x, hx⟩ := hne
  exact top_exists ⟨x, (mem_ballot hR i).mpr (hS hx), hx⟩

theorem srb_eq_zero_of_not_mem {n : ℕ} (R : Profile α n) (A : Finset α) {x : α}
    (hx : x ∉ smith R A) : srb R A x = 0 := by
  unfold srb topCount
  have : (Finset.univ.filter fun i => top (R i) (smith R A) = some x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ h
    exact hx (top_mem h).1
  rw [this]
  simp

theorem topCount_le {n : ℕ} (R : Profile α n) (S : Finset α) (x : α) : topCount R S x ≤ n := by
  unfold topCount
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

theorem prefers_cons {a : α} {t : List α} {x y : α} :
    Prefers (a :: t) x y ↔ (a = x ∧ y ≠ x ∧ y ∈ t) ∨ (a ≠ x ∧ a ≠ y ∧ Prefers t x y) := by
  unfold Prefers
  by_cases hax : a = x
  · subst hax
    by_cases hya : y = a
    · subst hya
      simp
    · have hay : a ≠ y := fun h => hya h.symm
      simp [List.idxOf_cons_ne _ hay, hya]
  · by_cases hay : a = y
    · subst hay
      simp [hax]
    · have hya : y ≠ a := fun h => hay h.symm
      simp [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay, hax, hay, hya]

theorem prefers_filter (p : α → Bool) {l : List α} {x y : α} (hx : p x = true) (hy : p y = true) :
    Prefers (l.filter p) x y ↔ Prefers l x y := by
  induction l with
  | nil => simp [Prefers]
  | cons a t ih =>
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa, prefers_cons, prefers_cons, ih]
      simp [List.mem_filter, hy]
    · rw [List.filter_cons_of_neg hpa, ih, prefers_cons]
      have hax : a ≠ x := fun h => hpa (h ▸ hx)
      have hay : a ≠ y := fun h => hpa (h ▸ hy)
      simp [hax, hay]

theorem prefers_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) (i : Fin n) : Prefers (restrict R B i) x y ↔ Prefers (R i) x y := by
  unfold restrict
  exact prefers_filter _ (by simpa using hx) (by simpa using hy)

theorem support_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) : support (restrict R B) x y = support R x y := by
  unfold support
  congr 1
  apply Finset.filter_congr
  intro i _
  exact prefers_restrict R hx hy i

theorem beats_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) : Beats (restrict R B) x y ↔ Beats R x y := by
  unfold Beats
  rw [support_restrict R hx hy, support_restrict R hy hx]

theorem top_restrict {n : ℕ} (R : Profile α n) {B S : Finset α} (hS : S ⊆ B) (i : Fin n) :
    top (restrict R B i) S = top (R i) S := by
  unfold top restrict
  rw [List.find?_filter]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · simp [hx, hS hx]
  · simp [hx]

theorem topCount_restrict {n : ℕ} (R : Profile α n) {B S : Finset α} (hS : S ⊆ B) (x : α) :
    topCount (restrict R B) S x = topCount R S x := by
  unfold topCount
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [top_restrict R hS i]

theorem srb_nonneg {n : ℕ} (R : Profile α n) (A : Finset α) (x : α) : 0 ≤ srb R A x := by
  unfold srb
  positivity

theorem srb_isLottery' {n : ℕ} {A : Finset α} {R : Profile α n} (hn : 0 < n)
    (hA : A.Nonempty) (hR : IsProfileOn A R) : IsLottery A (srb R A) := by
  refine ⟨fun x => srb_nonneg R A x, fun x hx => ?_, ?_⟩
  · exact srb_eq_zero_of_not_mem R A (fun h => hx (smith_subset R A h))
  · unfold srb
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_topCount (smith R A) (smith_subset R A)
      (fun i => top_exists_of_profile hR (smith_subset R A) (smith_nonempty R hA) i)]
    have : (n : ℚ) ≠ 0 := by positivity
    exact div_self this

theorem sum_ite_top {n : ℕ} (R : Profile α n) (S : Finset α) (u : α → ℚ) (x : α) :
    (∑ j : Fin n, if top (R j) S = some x then u x else 0) = (topCount R S x : ℚ) * u x := by
  unfold topCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem expUtil_srb {n : ℕ} (A : Finset α) (R : Profile α n) (u : α → ℚ) :
    expUtil A u (srb R A) =
      (∑ j : Fin n, ∑ x ∈ A, if top (R j) (smith R A) = some x then u x else 0) / n := by
  unfold expUtil srb
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_ite_top]
  ring

theorem sum_top_eq {A S : Finset α} (hS : S ⊆ A) {l : List α} {a : α} (h : top l S = some a)
    (u : α → ℚ) : (∑ x ∈ A, if top l S = some x then u x else 0) = u a := by
  rw [h]
  have : a ∈ A := hS (top_mem h).1
  simp [this]

theorem beats_total {n : ℕ} {A : Finset α} {R : Profile α n} (hn : Odd n) (hR : IsProfileOn A R)
    {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : Beats R a b ∨ Beats R b a := by
  have h := support_add_eq hR ha hb hab
  unfold Beats
  obtain ⟨k, hk⟩ := hn
  omega

theorem remove_outsider {n : ℕ} {A : Finset α} {R : Profile α n}
    (hA : A.Nonempty) {d : α} (hd : d ∉ smith R A) :
    smith (restrict R (A.erase d)) (A.erase d) = smith R A ∧
      ∀ y, srb (restrict R (A.erase d)) (A.erase d) y = srb R A y := by
  have hSA := smith_subset R A
  have hSB : smith R A ⊆ A.erase d :=
    fun x hx => Finset.mem_erase.mpr ⟨fun h => hd (h ▸ hx), hSA hx⟩
  have hSdom := smith_dominant R hA
  have hBne : (A.erase d).Nonempty := (hSdom.1).mono hSB
  have hdom1 : IsDominant (restrict R (A.erase d)) (A.erase d) (smith R A) := by
    refine ⟨hSdom.1, hSB, fun x hx y hy hyS => ?_⟩
    rw [beats_restrict R (hSB hx) hy]
    exact hSdom.2.2 x hx y (Finset.mem_of_mem_erase hy) hyS
  have hsub1 := smith_subset_of_dominant _ hdom1
  have hTdom := smith_dominant (restrict R (A.erase d)) hBne
  have hdom2 : IsDominant R A (smith (restrict R (A.erase d)) (A.erase d)) := by
    refine ⟨hTdom.1, fun x hx => Finset.mem_of_mem_erase (hTdom.2.1 hx), fun x hx y hy hyT => ?_⟩
    by_cases hyd : y = d
    · subst hyd
      exact hSdom.2.2 x (hsub1 hx) y hy hd
    · have hyB : y ∈ A.erase d := Finset.mem_erase.mpr ⟨hyd, hy⟩
      exact (beats_restrict R (hTdom.2.1 hx) hyB).mp (hTdom.2.2 x hx y hyB hyT)
  have heq : smith (restrict R (A.erase d)) (A.erase d) = smith R A :=
    Finset.Subset.antisymm hsub1 (smith_subset_of_dominant _ hdom2)
  refine ⟨heq, fun y => ?_⟩
  unfold srb
  rw [heq, topCount_restrict R hSB]

theorem card_fin_filter (n : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i : Fin n => q i.val).card = ((Finset.range n).filter q).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if q i then 1 else 0) n]

theorem card_fin_Ico (N a b : ℕ) (hb : b ≤ N) :
    (Finset.univ.filter fun i : Fin N => a ≤ i.val ∧ i.val < b).card = b - a := by
  rw [card_fin_filter N (fun i => a ≤ i ∧ i < b)]
  have : (Finset.range N).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem prefers_three {x y z u v : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Prefers [x, y, z] u v ↔ (u = x ∧ v = y) ∨ (u = x ∧ v = z) ∨ (u = y ∧ v = z) := by
  rw [prefers_cons, prefers_cons, prefers_cons]
  have hnil : ¬ Prefers ([] : List α) u v := fun h => by simpa using h.1
  constructor
  · rintro (⟨rfl, -, hv⟩ | ⟨-, -, h⟩)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [List.mem_singleton] at hv
        exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · rcases h with ⟨rfl, -, hv⟩ | ⟨-, -, h⟩
      · rw [List.mem_singleton] at hv
        exact Or.inr (Or.inr ⟨rfl, hv⟩)
      · rcases h with ⟨-, -, hv⟩ | ⟨-, -, h⟩
        · exact absurd hv List.not_mem_nil
        · exact absurd h hnil
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hxy.symm, by simp⟩
    · exact Or.inl ⟨rfl, hxz.symm, by simp⟩
    · exact Or.inr ⟨hxy, hxz, Or.inl ⟨rfl, hyz.symm, by simp⟩⟩

theorem represents_three {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (u : α → ℚ)
    (h1 : u y < u x) (h2 : u z < u y) : Represents [x, y, z] u := by
  intro p q hpq
  rcases (prefers_three hxy hyz hxz).mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact lt_trans h2 h1
  · exact h2

theorem support_five {n k : ℕ} (hk : 1 ≤ k) (hnk : n = 2 * k + 1) (R : Profile α n)
    (l0 l1 l2 l3 l4 : List α)
    (h0 : ∀ i : Fin n, i.val = 0 → R i = l0) (h1 : ∀ i : Fin n, i.val = 1 → R i = l1)
    (h2 : ∀ i : Fin n, i.val = 2 → R i = l2)
    (h3 : ∀ i : Fin n, 3 ≤ i.val → i.val < k + 2 → R i = l3)
    (h4 : ∀ i : Fin n, k + 2 ≤ i.val → R i = l4) (x y : α) :
    support R x y = (if Prefers l0 x y then 1 else 0) + (if Prefers l1 x y then 1 else 0) +
      (if Prefers l2 x y then 1 else 0) + (k - 1) * (if Prefers l3 x y then 1 else 0) +
      (k - 1) * (if Prefers l4 x y then 1 else 0) := by
  subst hnk
  unfold support
  rw [Finset.card_filter]
  let g : ℕ → ℕ := fun m => if m = 0 then (if Prefers l0 x y then 1 else 0)
    else if m = 1 then (if Prefers l1 x y then 1 else 0)
    else if m = 2 then (if Prefers l2 x y then 1 else 0)
    else if m < k + 2 then (if Prefers l3 x y then 1 else 0)
    else (if Prefers l4 x y then 1 else 0)
  have hg : ∀ i : Fin (2 * k + 1), (if Prefers (R i) x y then 1 else 0) = g i.val := by
    intro i
    by_cases c0 : i.val = 0
    · simp [g, c0, h0 i c0]
    · by_cases c1 : i.val = 1
      · simp [g, c1, h1 i c1]
      · by_cases c2 : i.val = 2
        · simp [g, c2, h2 i c2]
        · by_cases c3 : i.val < k + 2
          · simp [g, c0, c1, c2, c3, h3 i (by omega) c3]
          · simp [g, c0, c1, c2, c3, h4 i (by omega)]
  rw [Finset.sum_congr rfl (fun i _ => hg i), Fin.sum_univ_eq_sum_range g (2 * k + 1),
    ← Finset.sum_range_add_sum_Ico g (show 3 ≤ 2 * k + 1 by omega),
    ← Finset.sum_Ico_consecutive g (show 3 ≤ k + 2 by omega) (show k + 2 ≤ 2 * k + 1 by omega)]
  have e1 : ∑ m ∈ Finset.range 3, g m = (if Prefers l0 x y then 1 else 0) +
      (if Prefers l1 x y then 1 else 0) + (if Prefers l2 x y then 1 else 0) := by
    simp [Finset.sum_range_succ, g]
  have e2 : ∑ m ∈ Finset.Ico 3 (k + 2), g m = (k - 1) * (if Prefers l3 x y then 1 else 0) := by
    have hc : ∀ m ∈ Finset.Ico 3 (k + 2), g m = (if Prefers l3 x y then 1 else 0) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hm.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      show k + 2 - 3 = k - 1 by omega]
  have e3 : ∑ m ∈ Finset.Ico (k + 2) (2 * k + 1), g m =
      (k - 1) * (if Prefers l4 x y then 1 else 0) := by
    have hc : ∀ m ∈ Finset.Ico (k + 2) (2 * k + 1), g m = (if Prefers l4 x y then 1 else 0) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      show 2 * k + 1 - (k + 2) = k - 1 by omega]
  rw [e1, e2, e3]
  ring

theorem expUtil_three {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (u p : α → ℚ) :
    expUtil {a, b, c} u p = u a * p a + u b * p b + u c * p c := by
  unfold expUtil
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  ring

theorem lottery_three {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {p : α → ℚ}
    (hp : IsLottery {a, b, c} p) : p a + p b + p c = 1 := by
  have h := hp.2.2
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h
  linarith

end MolnarAux_condorcet_consistent_not_strategyproof

open MolnarAux_condorcet_consistent_not_strategyproof

theorem solution {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (F : Finset α → Profile α n → α → ℚ)
    (hF : ∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R →
      IsLottery A (F A R))
    (hcond : ∀ (A : Finset α) (R : Profile α n) (x : α), IsProfileOn A R →
      IsCondorcetWinner R A x → F A R x = 1) :
    ¬ ∀ (A : Finset α) (R R' : Profile α n) (i : Fin n), IsProfileOn A R → IsProfileOn A R' →
      (∀ j, j ≠ i → R' j = R j) → ∀ u : α → ℚ, Represents (R i) u →
      expUtil A u (F A R') ≤ expUtil A u (F A R) := by
  intro hsp
  obtain ⟨k, hk⟩ := hn
  have hk1 : 1 ≤ k := by omega
  have hne : ({a, b, c} : Finset α).Nonempty := ⟨a, by simp⟩
  have r_abc : IsRanking ({a, b, c} : Finset α) [a, b, c] :=
    ⟨by simp [hab, hbc, hac], by ext w; simp⟩
  have r_bca : IsRanking ({a, b, c} : Finset α) [b, c, a] :=
    ⟨by simp [hab.symm, hbc, hac.symm], by ext w; simp; tauto⟩
  have r_cab : IsRanking ({a, b, c} : Finset α) [c, a, b] :=
    ⟨by simp [hab, hbc.symm, hac.symm], by ext w; simp; tauto⟩
  have r_bac : IsRanking ({a, b, c} : Finset α) [b, a, c] :=
    ⟨by simp [hab.symm, hbc, hac], by ext w; simp; tauto⟩
  have r_cba : IsRanking ({a, b, c} : Finset α) [c, b, a] :=
    ⟨by simp [hab.symm, hbc.symm, hac.symm], by ext w; simp; tauto⟩
  have r_acb : IsRanking ({a, b, c} : Finset α) [a, c, b] :=
    ⟨by simp [hab, hbc.symm, hac], by ext w; simp; tauto⟩
  let prof : List α → List α → List α → Profile α n := fun l0 l1 l2 i =>
    if i.val = 0 then l0 else if i.val = 1 then l1 else if i.val = 2 then l2
    else if i.val < k + 2 then [a, b, c] else [c, b, a]
  have hsupp : ∀ (l0 l1 l2 : List α) (x y : α), support (prof l0 l1 l2) x y =
      (if Prefers l0 x y then 1 else 0) + (if Prefers l1 x y then 1 else 0) +
      (if Prefers l2 x y then 1 else 0) + (k - 1) * (if Prefers [a, b, c] x y then 1 else 0) +
      (k - 1) * (if Prefers [c, b, a] x y then 1 else 0) := by
    intro l0 l1 l2 x y
    apply support_five hk1 hk (prof l0 l1 l2) l0 l1 l2 [a, b, c] [c, b, a]
    · intro i hi
      simp [prof, hi]
    · intro i hi
      simp [prof, hi]
    · intro i hi
      simp [prof, hi]
    · intro i hi1 hi2
      simp only [prof]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi2]
    · intro i hi
      simp only [prof]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hrank : ∀ l0 l1 l2 : List α, IsRanking ({a, b, c} : Finset α) l0 →
      IsRanking ({a, b, c} : Finset α) l1 → IsRanking ({a, b, c} : Finset α) l2 →
      IsProfileOn ({a, b, c} : Finset α) (prof l0 l1 l2) := by
    intro l0 l1 l2 h0 h1 h2 i
    simp only [prof]
    split_ifs <;> assumption
  have i0 : Fin n := ⟨0, by omega⟩
  have p1 := fun u v : α => prefers_three (u := u) (v := v) hab hbc hac
  have p2 := fun u v : α => prefers_three (u := u) (v := v) hbc hac.symm hab.symm
  have p3 := fun u v : α => prefers_three (u := u) (v := v) hac.symm hab hbc.symm
  have p4 := fun u v : α => prefers_three (u := u) (v := v) hab.symm hac hbc
  have p5 := fun u v : α => prefers_three (u := u) (v := v) hbc.symm hab.symm hac.symm
  have p6 := fun u v : α => prefers_three (u := u) (v := v) hac hbc.symm hab
  have hba := hab.symm
  have hcb := hbc.symm
  have hca := hac.symm
  -- the base (cyclic) profile and its lottery
  have hR := hrank [a, b, c] [b, c, a] [c, a, b] r_abc r_bca r_cab
  have hlot := hF _ _ hne hR
  have hsum := lottery_three hab hbc hac hlot
  have hmemA : ∀ y ∈ ({a, b, c} : Finset α), y = a ∨ y = b ∨ y = c := by
    intro y hy
    simpa using hy
  -- deviation 1: voter 0 reports b a c, making b the Condorcet winner
  have hR1 := hrank [b, a, c] [b, c, a] [c, a, b] r_bac r_bca r_cab
  have hcw1 : IsCondorcetWinner (prof [b, a, c] [b, c, a] [c, a, b]) {a, b, c} b := by
    refine ⟨by simp, fun y hy hyb => ?_⟩
    rcases hmemA y hy with rfl | rfl | rfl
    · unfold Beats
      rw [hsupp, hsupp]
      simp [p1, p2, p3, p4, p5, hab, hbc, hac, hba, hcb, hca]
    · exact absurd rfl hyb
    · unfold Beats
      rw [hsupp, hsupp]
      simp [p1, p2, p3, p4, p5, hab, hbc, hac, hba, hcb, hca]
  -- deviation 2: voter 1 reports c b a, making c the Condorcet winner
  have hR2 := hrank [a, b, c] [c, b, a] [c, a, b] r_abc r_cba r_cab
  have hcw2 : IsCondorcetWinner (prof [a, b, c] [c, b, a] [c, a, b]) {a, b, c} c := by
    refine ⟨by simp, fun y hy hyc => ?_⟩
    rcases hmemA y hy with rfl | rfl | rfl
    · unfold Beats
      rw [hsupp, hsupp]
      simp [p1, p2, p3, p4, p5, hab, hbc, hac, hba, hcb, hca]
    · unfold Beats
      rw [hsupp, hsupp]
      simp [p1, p2, p3, p4, p5, hab, hbc, hac, hba, hcb, hca]
    · exact absurd rfl hyc
  -- deviation 3: voter 2 reports a c b, making a the Condorcet winner
  have hR3 := hrank [a, b, c] [b, c, a] [a, c, b] r_abc r_bca r_acb
  have hcw3 : IsCondorcetWinner (prof [a, b, c] [b, c, a] [a, c, b]) {a, b, c} a := by
    refine ⟨by simp, fun y hy hya => ?_⟩
    rcases hmemA y hy with rfl | rfl | rfl
    · exact absurd rfl hya
    · unfold Beats
      rw [hsupp, hsupp]
      simp [p1, p2, p3, p4, p5, p6, hab, hbc, hac, hba, hcb, hca]
    · unfold Beats
      rw [hsupp, hsupp]
      simp [p1, p2, p3, p4, p5, p6, hab, hbc, hac, hba, hcb, hca]
  -- lotteries after the deviations are degenerate
  have hl1 := hF _ _ hne hR1
  have hs1 := lottery_three hab hbc hac hl1
  have hw1 := hcond _ _ b hR1 hcw1
  have hl2 := hF _ _ hne hR2
  have hs2 := lottery_three hab hbc hac hl2
  have hw2 := hcond _ _ c hR2 hcw2
  have hl3 := hF _ _ hne hR3
  have hs3 := lottery_three hab hbc hac hl3
  have hw3 := hcond _ _ a hR3 hcw3
  -- the three strategy-proofness inequalities
  have e1 := hsp {a, b, c} (prof [a, b, c] [b, c, a] [c, a, b]) (prof [b, a, c] [b, c, a] [c, a, b])
    ⟨0, by omega⟩ hR hR1
    (by
      intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [prof]
      rw [if_neg hj0, if_neg hj0])
    (fun x => if x = a then 1 else if x = b then 0 else -2)
    (by
      have : prof [a, b, c] [b, c, a] [c, a, b] ⟨0, by omega⟩ = [a, b, c] := by simp [prof]
      rw [this]
      apply represents_three hab hbc hac
      · simp [hba]
      · simp [hba, hca, hcb])
  have e2 := hsp {a, b, c} (prof [a, b, c] [b, c, a] [c, a, b]) (prof [a, b, c] [c, b, a] [c, a, b])
    ⟨1, by omega⟩ hR hR2
    (by
      intro j hj
      have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
      simp only [prof]
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0, if_pos hj0]
      · rw [if_neg hj0, if_neg hj0, if_neg hj1, if_neg hj1])
    (fun x => if x = b then 1 else if x = c then 0 else -2)
    (by
      have : prof [a, b, c] [b, c, a] [c, a, b] ⟨1, by omega⟩ = [b, c, a] := by simp [prof]
      rw [this]
      apply represents_three hbc hca hba
      · simp [hcb]
      · simp [hab, hac, hcb])
  have e3 := hsp {a, b, c} (prof [a, b, c] [b, c, a] [c, a, b]) (prof [a, b, c] [b, c, a] [a, c, b])
    ⟨2, by omega⟩ hR hR3
    (by
      intro j hj
      have hj2 : j.val ≠ 2 := fun h => hj (Fin.ext h)
      simp only [prof]
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0, if_pos hj0]
      · by_cases hj1 : j.val = 1
        · rw [if_neg hj0, if_neg hj0, if_pos hj1, if_pos hj1]
        · rw [if_neg hj0, if_neg hj0, if_neg hj1, if_neg hj1, if_neg hj2, if_neg hj2])
    (fun x => if x = c then 1 else if x = a then 0 else -2)
    (by
      have : prof [a, b, c] [b, c, a] [c, a, b] ⟨2, by omega⟩ = [c, a, b] := by simp [prof]
      rw [this]
      apply represents_three hca hab hcb
      · simp [hac]
      · simp [hac, hba, hbc])
  rw [expUtil_three hab hbc hac, expUtil_three hab hbc hac] at e1 e2 e3
  simp only [if_true, if_neg hba, if_neg hca, if_neg hcb, if_neg hab, if_neg hac, if_neg hbc] at e1 e2 e3
  have n1 := hl1.1 a
  have n1' := hl1.1 c
  have n2 := hl2.1 a
  have n2' := hl2.1 b
  have n3 := hl3.1 b
  have n3' := hl3.1 c
  have q1 := hlot.1 a
  have q2 := hlot.1 b
  have q3 := hlot.1 c
  nlinarith
