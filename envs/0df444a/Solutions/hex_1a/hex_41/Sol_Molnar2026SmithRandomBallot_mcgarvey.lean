-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.mcgarvey
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:55:48.806617+00:00
-- url     : https://prove2.me/submissions/d806588b-c12d-492d-85cf-bed887401dc2

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

open Molnar2026SmithRandomBallot

namespace MolnarAux_mcgarvey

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

theorem head_of_prefers_next {ρ : List α} (hnd : ρ.Nodup) {x : α} (hx : x ∈ ρ)
    (h : Prefers ρ (ρ.next x hx) x) : ρ.head? = some (ρ.next x hx) := by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  have hnext := List.next_getElem ρ hnd s hs
  rw [hnext] at h ⊢
  have hlt := h.2
  rw [hnd.idxOf_getElem, hnd.idxOf_getElem] at hlt
  have hs1 : s + 1 = ρ.length := by
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at hlt
    omega
  have e : (s + 1) % ρ.length = 0 := by rw [hs1, Nat.mod_self]
  rw [getElem_congr_idx e, List.head?_eq_getElem?, List.getElem?_eq_getElem]

theorem next_ne_self {ρ : List α} (hnd : ρ.Nodup) (hlen : 2 ≤ ρ.length) {x : α} (hx : x ∈ ρ) :
    ρ.next x hx ≠ x := by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  rw [List.next_getElem ρ hnd s hs]
  intro h
  have h2 := (hnd.getElem_inj_iff).mp h
  by_cases hs1 : s + 1 < ρ.length
  · rw [Nat.mod_eq_of_lt hs1] at h2
    omega
  · have : s + 1 = ρ.length := by omega
    rw [this, Nat.mod_self] at h2
    omega

theorem prefers_append {l₁ l₂ : List α} {x y : α} :
    Prefers (l₁ ++ l₂) x y ↔
      (x ∈ l₁ ∧ y ∉ l₁ ∧ y ∈ l₂) ∨ Prefers l₁ x y ∨ (x ∉ l₁ ∧ y ∉ l₁ ∧ Prefers l₂ x y) := by
  unfold Prefers
  by_cases hx : x ∈ l₁
  · have hxlt := List.idxOf_lt_length_of_mem hx
    by_cases hy : y ∈ l₁
    · rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hy]
      constructor
      · rintro ⟨_, h⟩
        exact Or.inr (Or.inl ⟨hy, h⟩)
      · rintro (⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact absurd hy h
        · exact ⟨List.mem_append_left _ hy, h⟩
        · exact absurd hx h
    · rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hy]
      constructor
      · rintro ⟨h, _⟩
        rcases List.mem_append.mp h with h | h
        · exact absurd h hy
        · exact Or.inl ⟨hx, hy, h⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨List.mem_append_right _ h, by omega⟩
        · exact absurd h hy
        · exact absurd hx h
  · have hxeq := List.idxOf_eq_length_iff.mpr hx
    by_cases hy : y ∈ l₁
    · have hylt := List.idxOf_lt_length_of_mem hy
      rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_mem hy]
      constructor
      · rintro ⟨_, h⟩
        omega
      · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩)
        · exact absurd h hx
        · omega
        · exact absurd hy h
    · rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy]
      constructor
      · rintro ⟨h, h'⟩
        rcases List.mem_append.mp h with h | h
        · exact absurd h hy
        · exact Or.inr (Or.inr ⟨hx, hy, h, by omega⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, h'⟩)
        · exact absurd h hx
        · exact absurd h hy
        · exact ⟨List.mem_append_right _ h, by omega⟩

theorem prefers_block_BB {p q L : List α} {c y y' : α} (hyL : y ∉ L) (hy'L : y' ∉ L)
    (hcy : c ≠ y) (hcy' : c ≠ y') :
    Prefers (p ++ (L ++ q)) y y' ↔ Prefers (p ++ c :: q) y y' := by
  have n1 : ¬ Prefers L y y' := fun h => hy'L h.1
  have hy'c : y' ≠ c := fun h => hcy' h.symm
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hy'L, n1, hcy, hcy', hy'c, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false]

theorem prefers_block_BC {p q L : List α} {c y z : α} (hyL : y ∉ L) (hzL : z ∈ L)
    (hzp : z ∉ p) (hcp : c ∉ p) (hcy : c ≠ y) :
    Prefers (p ++ (L ++ q)) y z ↔ Prefers (p ++ c :: q) y c := by
  have n1 : ¬ Prefers p y z := fun h => hzp h.1
  have n2 : ¬ Prefers p y c := fun h => hcp h.1
  have n3 : ¬ Prefers L y z := fun h => hyL (prefers_mem_left h)
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hzL, hzp, hcp, n1, n2, n3, hcy, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false, true_or]

theorem prefers_block_CB {p q L : List α} {c y z : α} (hyL : y ∉ L) (hzL : z ∈ L)
    (hzp : z ∉ p) (hcp : c ∉ p) (hyc : y ≠ c) :
    Prefers (p ++ (L ++ q)) z y ↔ Prefers (p ++ c :: q) c y := by
  have n1 : ¬ Prefers p z y := fun h => hzp (prefers_mem_left h)
  have n2 : ¬ Prefers p c y := fun h => hcp (prefers_mem_left h)
  have n3 : ¬ Prefers L z y := fun h => hyL h.1
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hzL, hzp, hcp, n1, n2, n3, hyc, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false, true_or]

theorem prefers_nil {u v : α} : ¬ Prefers ([] : List α) u v := fun h => List.not_mem_nil h.1

theorem prefers_reverse {l : List α} (hl : l.Nodup) {u v : α} :
    Prefers l.reverse u v ↔ Prefers l v u := by
  induction l with
  | nil => exact ⟨fun h => absurd h prefers_nil, fun h => absurd h prefers_nil⟩
  | cons a t ih =>
    have hat : a ∉ t := (List.nodup_cons.mp hl).1
    have ih' := ih (List.nodup_cons.mp hl).2
    rw [List.reverse_cons, prefers_append, prefers_cons (t := t), ih', prefers_cons]
    simp only [List.mem_reverse, List.mem_singleton]
    constructor
    · rintro (⟨hu, hv, hva⟩ | h | ⟨_, _, h⟩)
      · exact Or.inl ⟨hva.symm, fun h => hv (h ▸ hu), hu⟩
      · exact Or.inr ⟨fun h' => hat (h' ▸ prefers_mem_left h), fun h' => hat (h' ▸ h.1), h⟩
      · rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact absurd h List.not_mem_nil
        · exact absurd h prefers_nil
    · rintro (⟨hav, huv, hut⟩ | ⟨_, _, h⟩)
      · exact Or.inl ⟨hut, hav ▸ hat, hav.symm⟩
      · exact Or.inr (Or.inl h)

theorem support_cons {n : ℕ} (b : List α) (R : Profile α n) (u v : α) :
    support (Fin.cons b R : Profile α (n + 1)) u v =
      (if Prefers b u v then 1 else 0) + support R u v := by
  unfold support
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem margin_cons {n : ℕ} (b : List α) (R : Profile α n) (u v : α) :
    margin (Fin.cons b R : Profile α (n + 1)) u v =
      ((if Prefers b u v then (1 : ℤ) else 0) - (if Prefers b v u then 1 else 0)) +
        margin R u v := by
  unfold margin
  rw [support_cons, support_cons]
  push_cast
  ring

theorem mcg_pair {r : List α} {x y : α} (hr : r.Nodup) (hxr : x ∉ r) (hyr : y ∉ r) (hxy : x ≠ y)
    {u v : α} (huv : u ≠ v) (hu : u = x ∨ u = y ∨ u ∈ r) (hv : v = x ∨ v = y ∨ v ∈ r) :
    ((if Prefers (x :: y :: r) u v then (1 : ℤ) else 0) -
        (if Prefers (x :: y :: r) v u then 1 else 0)) +
      ((if Prefers (r.reverse ++ [x, y]) u v then (1 : ℤ) else 0) -
        (if Prefers (r.reverse ++ [x, y]) v u then 1 else 0)) =
      (if u = x ∧ v = y then 2 else 0) - (if v = x ∧ u = y then 2 else 0) := by
  have P1 : ∀ u v, Prefers (x :: y :: r) u v ↔
      (x = u ∧ v ≠ u ∧ (v = y ∨ v ∈ r)) ∨
        (x ≠ u ∧ x ≠ v ∧ ((y = u ∧ v ≠ u ∧ v ∈ r) ∨ (y ≠ u ∧ y ≠ v ∧ Prefers r u v))) := by
    intro u v
    rw [prefers_cons, prefers_cons, List.mem_cons]
  have P2 : ∀ u v, Prefers (r.reverse ++ [x, y]) u v ↔
      (u ∈ r ∧ v ∉ r ∧ (v = x ∨ v = y)) ∨ Prefers r v u ∨
        (u ∉ r ∧ v ∉ r ∧ x = u ∧ v ≠ u ∧ v = y) := by
    intro u v
    rw [prefers_append, prefers_reverse hr, prefers_cons, prefers_cons]
    simp only [List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, and_false,
      false_or, prefers_nil]
  have hyx : y ≠ x := fun h => hxy h.symm
  have nx1 : ∀ w, ¬ Prefers r x w := fun w h => hxr (prefers_mem_left h)
  have nx2 : ∀ w, ¬ Prefers r w x := fun w h => hxr h.1
  have ny1 : ∀ w, ¬ Prefers r y w := fun w h => hyr (prefers_mem_left h)
  have ny2 : ∀ w, ¬ Prefers r w y := fun w h => hyr h.1
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact absurd (hu.trans hv.symm) huv
  · subst hu; subst hv
    simp [P1, P2, nx1, nx2, ny1, ny2, hxy, hyx, hxr, hyr]
  · subst hu
    have hvx : v ≠ u := fun h => hxr (h ▸ hv)
    have hvy : v ≠ y := fun h => hyr (h ▸ hv)
    simp [P1, P2, nx1, nx2, ny1, ny2, hxy, hyx, hxr, hyr, hv, hvx, hvy, hvx.symm, hvy.symm]
  · subst hu; subst hv
    simp [P1, P2, nx1, nx2, ny1, ny2, hxy, hyx, hxr, hyr]
  · exact absurd (hu.trans hv.symm) huv
  · subst hu
    have hvx : v ≠ x := fun h => hxr (h ▸ hv)
    have hvy : v ≠ u := fun h => hyr (h ▸ hv)
    simp [P1, P2, nx1, nx2, ny1, ny2, hxy, hyx, hxr, hyr, hv, hvx, hvy, hvx.symm, hvy.symm]
  · subst hv
    have hux : u ≠ v := fun h => hxr (h ▸ hu)
    have huy : u ≠ y := fun h => hyr (h ▸ hu)
    simp [P1, P2, nx1, nx2, ny1, ny2, hxy, hyx, hxr, hyr, hu, hux, huy, hux.symm, huy.symm]
  · subst hv
    have hux : u ≠ x := fun h => hxr (h ▸ hu)
    have huy : u ≠ v := fun h => hyr (h ▸ hu)
    simp [P1, P2, nx1, nx2, ny1, ny2, hxy, hyx, hxr, hyr, hu, hux, huy, hux.symm, huy.symm]
  · have hux : u ≠ x := fun h => hxr (h ▸ hu)
    have huy : u ≠ y := fun h => hyr (h ▸ hu)
    have hvx : v ≠ x := fun h => hxr (h ▸ hv)
    have hvy : v ≠ y := fun h => hyr (h ▸ hv)
    have n1 : ¬ Prefers r u v ∨ ¬ Prefers r v u := by
      by_cases h : Prefers r u v
      · exact Or.inr (prefers_asymm h)
      · exact Or.inl h
    simp only [P1, P2, hu, hv, hux, huy, hvx, hvy, hux.symm, huy.symm, hvx.symm, hvy.symm,
      ne_eq, not_false_eq_true, true_and, false_and, and_false, false_or, or_false, not_true_eq_false,
      and_self, ite_false, if_false]
    ring

end MolnarAux_mcgarvey

open MolnarAux_mcgarvey

theorem solution {α : Type*} [DecidableEq α] (A : Finset α) (T : α → α → Prop)
    (hT : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (T x y ↔ ¬ T y x)) (p : List α) (hp : IsRanking A p) :
    ∃ (n : ℕ) (R : Profile α n), Odd n ∧ 3 ≤ n ∧ IsProfileOn A R ∧ (∃ i, R i = p) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → T x y → margin R x y = 1 := by
  classical
  have hpmem : ∀ w, w ∈ p ↔ w ∈ A := fun w => by rw [← hp.2, List.mem_toFinset]
  have key : ∀ S : Finset (α × α), (∀ q ∈ S, q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 ≠ q.2) →
      ∃ (n : ℕ) (R : Profile α n), Odd n ∧ 3 ≤ n ∧ IsProfileOn A R ∧ (∃ i, R i = p) ∧
        ∀ u ∈ A, ∀ v ∈ A, u ≠ v → margin R u v =
          ((if Prefers p u v then (1 : ℤ) else 0) - (if Prefers p v u then 1 else 0)) +
            ((if (u, v) ∈ S then 2 else 0) - (if (v, u) ∈ S then 2 else 0)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨3, ![p, p, p.reverse], by decide, le_refl _, ?_, ⟨0, rfl⟩, ?_⟩
      · intro i
        fin_cases i
        · exact hp
        · exact hp
        · show IsRanking A p.reverse
          exact ⟨List.nodup_reverse.mpr hp.1, by rw [List.toFinset_reverse]; exact hp.2⟩
      · intro u _ v _ _
        unfold margin support
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, prefers_reverse hp.1, Finset.notMem_empty, if_false]
        by_cases h1 : Prefers p u v <;> by_cases h2 : Prefers p v u <;> simp [h1, h2]
    | insert q S hq ih =>
      intro hS
      obtain ⟨n, R, hodd, h3, hprof, ⟨i, hi⟩, hm⟩ :=
        ih (fun q' hq' => hS q' (Finset.mem_insert_of_mem hq'))
      obtain ⟨hxA, hyA, hxy⟩ := hS q (Finset.mem_insert_self q S)
      obtain ⟨x, y⟩ := q
      simp only at hxA hyA hxy
      obtain ⟨r, hrdef⟩ : ∃ r, r = p.filter (fun w => decide (w ≠ x ∧ w ≠ y)) := ⟨_, rfl⟩
      have hrnd : r.Nodup := hrdef ▸ hp.1.filter _
      have hrmem : ∀ w, w ∈ r ↔ w ∈ A ∧ w ≠ x ∧ w ≠ y := by
        intro w
        rw [hrdef, List.mem_filter, hpmem, decide_eq_true_eq]
      have hxr : x ∉ r := fun h => ((hrmem x).mp h).2.1 rfl
      have hyr : y ∉ r := fun h => ((hrmem y).mp h).2.2 rfl
      have hcase : ∀ w, w ∈ A → w = x ∨ w = y ∨ w ∈ r := by
        intro w hw
        by_cases h1 : w = x
        · exact Or.inl h1
        · by_cases h2 : w = y
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ((hrmem w).mpr ⟨hw, h1, h2⟩))
      have hb1 : IsRanking A (x :: y :: r) := by
        refine ⟨?_, ?_⟩
        · rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
          exact ⟨fun h => h.elim hxy hxr, hyr, hrnd⟩
        · ext w
          rw [List.mem_toFinset, List.mem_cons, List.mem_cons]
          constructor
          · rintro (h | h | h)
            · exact h ▸ hxA
            · exact h ▸ hyA
            · exact ((hrmem w).mp h).1
          · exact hcase w
      have hb2 : IsRanking A (r.reverse ++ [x, y]) := by
        refine ⟨?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨List.nodup_reverse.mpr hrnd, ?_, ?_⟩
          · rw [List.nodup_cons, List.mem_singleton]
            exact ⟨hxy, List.nodup_singleton y⟩
          · intro a ha b hb hab
            rw [List.mem_reverse] at ha
            rw [List.mem_cons, List.mem_singleton] at hb
            rcases hb with hb | hb
            · exact hxr (hb ▸ hab ▸ ha)
            · exact hyr (hb ▸ hab ▸ ha)
        · ext w
          rw [List.mem_toFinset, List.mem_append, List.mem_reverse, List.mem_cons,
            List.mem_singleton]
          constructor
          · rintro (h | h | h)
            · exact ((hrmem w).mp h).1
            · exact h ▸ hxA
            · exact h ▸ hyA
          · intro hw
            rcases hcase w hw with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
      refine ⟨n + 2, Fin.cons (x :: y :: r) (Fin.cons (r.reverse ++ [x, y]) R),
        hodd.add_even even_two, by omega, ?_, ⟨i.succ.succ, ?_⟩, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [Fin.cons_zero]
          exact hb1
        · rw [Fin.cons_succ]
          refine Fin.cases ?_ (fun j => ?_) j
          · rw [Fin.cons_zero]
            exact hb2
          · rw [Fin.cons_succ]
            exact hprof j
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hi
      · intro u hu v hv huv
        have e1 : (if (u, v) ∈ insert (x, y) S then (2 : ℤ) else 0) =
            (if u = x ∧ v = y then 2 else 0) + (if (u, v) ∈ S then 2 else 0) := by
          by_cases h : u = x ∧ v = y
          · obtain ⟨rfl, rfl⟩ := h
            simp [hq]
          · have hne : (u, v) ≠ (x, y) := fun h' => h ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
            simp [Finset.mem_insert, hne, h]
        have e2 : (if (v, u) ∈ insert (x, y) S then (2 : ℤ) else 0) =
            (if v = x ∧ u = y then 2 else 0) + (if (v, u) ∈ S then 2 else 0) := by
          by_cases h : v = x ∧ u = y
          · obtain ⟨rfl, rfl⟩ := h
            simp [hq]
          · have hne : (v, u) ≠ (x, y) := fun h' => h ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
            simp [Finset.mem_insert, hne, h]
        rw [margin_cons, margin_cons, hm u hu v hv huv, e1, e2]
        have h := mcg_pair hrnd hxr hyr hxy huv (hcase u hu) (hcase v hv)
        linarith
  obtain ⟨n, R, hodd, h3, hprof, hi, hm⟩ :=
    key ((A ×ˢ A).filter (fun q => q.1 ≠ q.2 ∧ T q.1 q.2 ∧ Prefers p q.2 q.1)) (by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨hq.1.1, hq.1.2, hq.2.1⟩)
  refine ⟨n, R, hodd, h3, hprof, hi, fun x hx y hy hxy hTxy => ?_⟩
  rw [hm x hx y hy hxy]
  have hTyx : ¬ T y x := (hT x hx y hy hxy).mp hTxy
  have h2 : (y, x) ∉ (A ×ˢ A).filter (fun q => q.1 ≠ q.2 ∧ T q.1 q.2 ∧ Prefers p q.2 q.1) := by
    rw [Finset.mem_filter]
    exact fun h => hTyx h.2.2.1
  rcases prefers_total ((hpmem x).mpr hx) ((hpmem y).mpr hy) hxy with h | h
  · have h' := prefers_asymm h
    have h1 : (x, y) ∉ (A ×ˢ A).filter (fun q => q.1 ≠ q.2 ∧ T q.1 q.2 ∧ Prefers p q.2 q.1) := by
      rw [Finset.mem_filter]
      exact fun hh => h' hh.2.2.2
    rw [if_pos h, if_neg h', if_neg h1, if_neg h2]
    norm_num
  · have h' := prefers_asymm h
    have h1 : (x, y) ∈ (A ×ˢ A).filter (fun q => q.1 ≠ q.2 ∧ T q.1 q.2 ∧ Prefers p q.2 q.1) := by
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, hxy, hTxy, h⟩
    rw [if_neg h', if_pos h, if_pos h1, if_neg h2]
    norm_num
