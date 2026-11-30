-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_A_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:57:13.607813+00:00
-- url     : https://prove2.me/submissions/4e9d58b5-890d-418f-a9f9-f111efda0c2c

import Mathlib

set_option autoImplicit false

namespace FullHolantFA9

abbrev V := Fin 3 → ZMod 2

theorem zmod_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

theorem add_self (v : V) : v + v = 0 := funext fun i => zmod_add_self (v i)

theorem sub_eq_add' (a b : V) : a - b = a + b := by
  rw [sub_eq_add_neg]; congr 1
  rw [neg_eq_iff_add_eq_zero, add_self]

theorem eq_of_add_eq_zero {a b : V} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, add_self, add_zero, zero_add] at this
  exact this

/-- the swap `S △ {p, q}` -/
theorem swap_eq (S : Finset V) {p q : V} (hp : p ∈ S) (hq : q ∉ S) :
    symmDiff S {p, q} = insert q (S.erase p) := by
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
  by_cases hz1 : z = p
  · subst hz1; simp [hp, hpq]
  · by_cases hz2 : z = q
    · subst hz2; simp [hq, hpq.symm]
    · simp [hz1, hz2]

theorem swap_card (S : Finset V) {p q : V} (hp : p ∈ S) (hq : q ∉ S) :
    (symmDiff S {p, q}).card = S.card := by
  rw [swap_eq S hp hq, Finset.card_insert_of_notMem (fun h => hq (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hp]
  have : 0 < S.card := Finset.card_pos.2 ⟨p, hp⟩
  omega

theorem swap_sum (S : Finset V) {p q : V} (hp : p ∈ S) (hq : q ∉ S) :
    ∑ s ∈ symmDiff S {p, q}, s = ∑ s ∈ S, s + p + q := by
  rw [swap_eq S hp hq, Finset.sum_insert (fun h => hq (Finset.mem_of_mem_erase h))]
  have h := Finset.add_sum_erase S (fun s => s) hp
  rw [← h]
  have := add_self p
  calc q + ∑ s ∈ S.erase p, s = (p + p) + ∑ s ∈ S.erase p, s + q := by rw [add_self]; abel
    _ = _ := by abel

theorem mem_swap_right (S : Finset V) {p q : V} (hp : p ∈ S) (hq : q ∉ S) :
    q ∈ symmDiff S {p, q} := by
  rw [swap_eq S hp hq]; exact Finset.mem_insert_self _ _

theorem not_mem_swap_left (S : Finset V) {p q : V} (hp : p ∈ S) (hq : q ∉ S) :
    p ∉ symmDiff S {p, q} := by
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  rw [swap_eq S hp hq]; simp [hpq]

theorem mem_swap_iff (S : Finset V) {p q : V} (hp : p ∈ S) (hq : q ∉ S) (z : V) :
    z ∈ symmDiff S {p, q} ↔ z = q ∨ (z ≠ p ∧ z ∈ S) := by
  rw [swap_eq S hp hq]; simp

variable (c : Finset V → ℂ) (lam : Sym2 V → ℂ)

/-- Non-planes have coefficient zero. -/
theorem nonplane_zero
    (hrel : ∀ S : Finset V, S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      c S + c (symmDiff S {p, q}) =
        if (∑ s ∈ S, s = 0 ∨ ∑ s ∈ S, s = p + q) then lam s(p, q) else 0)
    (S : Finset V) (hS : S.card = 4) (ht : ∑ s ∈ S, s ≠ 0) : c S = 0 := by
  set t := ∑ s ∈ S, s with htdef
  obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hcomp : (Finset.univ \ S).card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hS]; rfl
  set C := (Finset.univ \ S).erase (a + t) with hC
  have hC3 : 3 ≤ C.card := by
    have : (Finset.univ \ S).card - 1 ≤ C.card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨x, hx⟩ : C.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨y, hy⟩ : (C.erase x).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem hx]; omega)
  have hyx : y ≠ x := Finset.ne_of_mem_erase hy
  have hyC : y ∈ C := Finset.mem_of_mem_erase hy
  have hxS : x ∉ S := (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hx)).2
  have hyS : y ∉ S := (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hyC)).2
  have hxat : x ≠ a + t := Finset.ne_of_mem_erase hx
  have hyat : y ≠ a + t := Finset.ne_of_mem_erase hyC
  have hay : a ≠ y := fun h => hyS (h ▸ ha)
  -- the three swaps
  set S1 := symmDiff S {a, x} with hS1
  have hS1c : S1.card = 4 := by rw [hS1, swap_card S ha hxS, hS]
  have hS1s : ∑ s ∈ S1, s = t + a + x := swap_sum S ha hxS
  have hxS1 : x ∈ S1 := mem_swap_right S ha hxS
  have hyS1 : y ∉ S1 := by
    rw [hS1, mem_swap_iff S ha hxS]; rintro (h | ⟨_, h⟩)
    · exact hyx h
    · exact hyS h
  set S2 := symmDiff S1 {x, y} with hS2
  have hS2c : S2.card = 4 := by rw [hS2, swap_card S1 hxS1 hyS1, hS1c]
  have hS2s : ∑ s ∈ S2, s = t + a + y := by
    rw [hS2, swap_sum S1 hxS1 hyS1, hS1s]
    calc t + a + x + x + y = t + a + (x + x) + y := by abel
      _ = t + a + y := by rw [add_self, add_zero]
  have hyS2 : y ∈ S2 := mem_swap_right S1 hxS1 hyS1
  have haS2 : a ∉ S2 := by
    rw [hS2, mem_swap_iff S1 hxS1 hyS1, hS1, mem_swap_iff S ha hxS]
    rintro (h | ⟨_, h | ⟨h, _⟩⟩)
    · exact hay h
    · exact hxS (h ▸ ha)
    · exact h rfl
  have hback : symmDiff S2 {y, a} = S := by
    ext z
    rw [mem_swap_iff S2 hyS2 haS2, hS2, mem_swap_iff S1 hxS1 hyS1, hS1, mem_swap_iff S ha hxS]
    constructor
    · rintro (rfl | ⟨h1, h2 | ⟨h3, h4 | ⟨h5, h6⟩⟩⟩)
      · exact ha
      · exact absurd h2 h1
      · exact absurd h4 h3
      · exact h6
    · intro hz
      by_cases hza : z = a
      · left; exact hza
      · right
        refine ⟨fun h => hyS (h ▸ hz), Or.inr ⟨fun h => hxS (h ▸ hz), Or.inr ⟨hza, hz⟩⟩⟩
  -- the three relations
  have h1 := hrel S hS a ha x hxS
  have h2 := hrel S1 hS1c x hxS1 y hyS1
  have h3 := hrel S2 hS2c y hyS2 a haS2
  rw [hback] at h3
  have hn1 : ¬ (t = 0 ∨ t = a + x) := by
    rintro (h | h)
    · exact ht h
    · apply hxat
      rw [h]
      calc x = (a + a) + x := by rw [add_self, zero_add]
        _ = a + (a + x) := by abel
  have hn2 : ¬ (t + a + x = 0 ∨ t + a + x = x + y) := by
    rintro (h | h)
    · apply hn1; right
      have e := eq_of_add_eq_zero h
      calc t = t + a + a := by rw [add_assoc, add_self, add_zero]
        _ = x + a := by rw [e]
        _ = a + x := add_comm _ _
    · apply hyat
      have h' : t + a + x + x = x + y + x := by rw [h]
      calc y = x + y + x := by
            calc y = (x + x) + y := by rw [add_self, zero_add]
              _ = x + y + x := by abel
        _ = t + a + x + x := h'.symm
        _ = t + a + (x + x) := by abel
        _ = a + t := by rw [add_self, add_zero, add_comm]
  have hn3 : ¬ (t + a + y = 0 ∨ t + a + y = y + a) := by
    rintro (h | h)
    · apply hyat
      have := eq_of_add_eq_zero h
      rw [← this, add_comm]
    · apply ht
      have h' : t + a + y + (y + a) = y + a + (y + a) := by rw [h]
      rw [add_self] at h'
      calc t = t + (a + a) + (y + y) := by simp [add_self]
        _ = t + a + y + (y + a) := by abel
        _ = 0 := h'
  rw [← htdef, if_neg hn1] at h1
  rw [hS1s, if_neg hn2] at h2
  rw [hS2s, if_neg hn3] at h3
  linear_combination (h1 - h2 + h3) / 2


theorem plane_val
    (hrel : ∀ S : Finset V, S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      c S + c (symmDiff S {p, q}) =
        if (∑ s ∈ S, s = 0 ∨ ∑ s ∈ S, s = p + q) then lam s(p, q) else 0)
    (S : Finset V) (hS : S.card = 4) (h0 : ∑ s ∈ S, s = 0) (p q : V) (hp : p ∈ S) (hq : q ∉ S) :
    c S = lam s(p, q) := by
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  have hS' : (symmDiff S {p, q}).card = 4 := by rw [swap_card S hp hq, hS]
  have hz : c (symmDiff S {p, q}) = 0 := by
    apply nonplane_zero c lam hrel _ hS'
    rw [swap_sum S hp hq, h0, zero_add]
    intro h; exact hpq (eq_of_add_eq_zero h)
  have h := hrel S hS p hp q hq
  rw [if_pos (Or.inl h0), hz, add_zero] at h
  exact h

theorem planes_eq
    (hrel : ∀ S : Finset V, S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      c S + c (symmDiff S {p, q}) =
        if (∑ s ∈ S, s = 0 ∨ ∑ s ∈ S, s = p + q) then lam s(p, q) else 0)
    (S T : Finset V) (hS : S.card = 4) (hT : T.card = 4) (hS0 : ∑ s ∈ S, s = 0)
    (hT0 : ∑ s ∈ T, s = 0) (hne : (S ∩ T).Nonempty) : c S = c T := by
  obtain ⟨p, hp⟩ := hne
  have hu : (S ∪ T).card < 8 := by
    have h1 := Finset.card_union_add_card_inter S T
    have h2 := Finset.card_pos.2 ⟨p, hp⟩
    omega
  obtain ⟨q, hq⟩ : ∃ q, q ∉ S ∪ T := by
    by_contra hc
    push Not at hc
    have : S ∪ T = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this] at hu
    exact absurd hu (by decide)
  rw [Finset.mem_union, not_or] at hq
  rw [plane_val c lam hrel S hS hS0 p q (Finset.mem_inter.1 hp).1 hq.1,
    plane_val c lam hrel T hT hT0 p q (Finset.mem_inter.1 hp).2 hq.2]

/-- two fixed planes -/
def P0 : Finset V := Finset.univ.filter fun v => v 0 = 0
def P1 : Finset V := Finset.univ.filter fun v => v 1 = 0

theorem P0_card : P0.card = 4 := by decide
theorem P1_card : P1.card = 4 := by decide
theorem P0_sum : ∑ s ∈ P0, s = 0 := by decide
theorem P1_sum : ∑ s ∈ P1, s = 0 := by decide

theorem compl_P0_card : (Finset.univ \ P0).card = 4 := by decide
theorem compl_P0_sum : ∑ s ∈ Finset.univ \ P0, s = 0 := by decide

theorem all_planes
    (hrel : ∀ S : Finset V, S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      c S + c (symmDiff S {p, q}) =
        if (∑ s ∈ S, s = 0 ∨ ∑ s ∈ S, s = p + q) then lam s(p, q) else 0)
    (S : Finset V) (hS : S.card = 4) (hS0 : ∑ s ∈ S, s = 0) : c S = c P0 := by
  by_cases hne : (S ∩ P0).Nonempty
  · exact planes_eq c lam hrel S P0 hS P0_card hS0 P0_sum hne
  · have hdisj : Disjoint S P0 := Finset.disjoint_iff_inter_eq_empty.2
      (Finset.not_nonempty_iff_eq_empty.1 hne)
    have hsub : S ⊆ Finset.univ \ P0 := fun x hx =>
      Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 hdisj hx⟩
    have hEq : S = Finset.univ \ P0 := Finset.eq_of_subset_of_card_le hsub (by rw [compl_P0_card, hS])
    subst hEq
    rw [planes_eq c lam hrel _ P1 hS P1_card hS0 P1_sum (by decide),
      planes_eq c lam hrel P1 P0 P1_card P0_card P1_sum P0_sum (by decide)]

/-! ### four-sets with zero sum are exactly the affine planes -/

theorem zmod2_cases : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide

theorem four_elems (S : Finset V) (hS : S.card = 4) :
    ∃ a b c' d, a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧ S = {a, b, c', d} :=
  Finset.card_eq_four.1 hS

theorem sum_four {a b c' d : V} (h1 : a ≠ b) (h2 : a ≠ c') (h3 : a ≠ d) (h4 : b ≠ c')
    (h5 : b ≠ d) (h6 : c' ≠ d) : ∑ s ∈ ({a, b, c', d} : Finset V), s = a + b + c' + d := by
  rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
  abel

theorem add_ne_left {a b : V} (h : b ≠ 0) : a + b ≠ a := by
  intro e; apply h
  have := congrArg (a + ·) e
  simp only [← add_assoc, add_self, zero_add] at this
  exact this

theorem plane_iff (S : Finset V) (hS : S.card = 4) :
    ∑ s ∈ S, s = 0 ↔ ∃ E : AffineSubspace (ZMod 2) V,
      Module.finrank (ZMod 2) E.direction = 2 ∧ (S : Set V) = E := by
  obtain ⟨a, b, c', d, h1, h2, h3, h4, h5, h6, rfl⟩ := four_elems S hS
  rw [sum_four h1 h2 h3 h4 h5 h6]
  have hsub : ∀ x y : V, x ≠ y → x - y ≠ 0 := fun x y h e => h (sub_eq_zero.1 e)
  constructor
  · intro h0
    have hd : d = a + b + c' := (eq_of_add_eq_zero h0).symm
    let W : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {b - a, c' - a}
    refine ⟨AffineSubspace.mk' a W, ?_, ?_⟩
    · rw [AffineSubspace.direction_mk']
      have hli : LinearIndependent (ZMod 2) ![b - a, c' - a] := by
        rw [LinearIndependent.pair_iff]
        intro s t hst
        rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · simp only [zero_smul, one_smul, zero_add] at hst
          exact absurd hst (hsub c' a h2.symm)
        · simp only [zero_smul, one_smul, add_zero] at hst
          exact absurd hst (hsub b a h1.symm)
        · simp only [one_smul] at hst
          rw [sub_eq_add', sub_eq_add'] at hst
          exfalso; apply h4
          have : b + a + (c' + a) = b + c' := by
            calc b + a + (c' + a) = b + c' + (a + a) := by abel
              _ = b + c' := by rw [add_self, add_zero]
          rw [this] at hst
          exact eq_of_add_eq_zero hst
      have := finrank_span_eq_card hli
      simp only [Fintype.card_fin] at this
      have hr : Set.range ![b - a, c' - a] = {b - a, c' - a} := by
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
        rfl
      rw [hr] at this
      exact this
    · ext z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      rw [Submodule.mem_span_pair]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, 0, by simp⟩
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
        · refine ⟨1, 1, ?_⟩
          simp only [one_smul]
          rw [hd]
          simp only [sub_eq_add']
          abel
      · rintro ⟨s, t, hst⟩
        have hz : z = s • (b - a) + t • (c' - a) + a := by rw [hst, sub_add_cancel]
        rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
        · left; simpa using hz
        · right; right; left
          simp only [zero_smul, one_smul, zero_add] at hz; rw [hz, sub_add_cancel]
        · right; left
          simp only [zero_smul, one_smul, add_zero] at hz; rw [hz, sub_add_cancel]
        · right; right; right
          simp only [one_smul] at hz
          rw [hz, hd]
          simp only [sub_eq_add']
          calc b + a + (c' + a) + a = a + b + c' + (a + a) := by abel
            _ = a + b + c' := by rw [add_self, add_zero]
  · rintro ⟨E, -, hE⟩
    have hmem : ∀ x ∈ ({a, b, c', d} : Finset V), x ∈ E := fun x hx => by
      rw [← SetLike.mem_coe, ← hE]; exact hx
    have hx : c' - b + a ∈ E := by
      have := AffineSubspace.vadd_mem_of_mem_direction
        (AffineSubspace.vsub_mem_direction (hmem c' (by simp)) (hmem b (by simp)))
        (hmem a (by simp))
      simpa using this
    have hx' : a + b + c' ∈ ({a, b, c', d} : Finset V) := by
      rw [← Finset.mem_coe, hE]
      have : c' - b + a = a + b + c' := by rw [sub_eq_add']; abel
      rw [← this]; exact hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with h | h | h | h
    · exfalso; apply h4
      apply eq_of_add_eq_zero
      calc b + c' = a + b + c' + a := by
            rw [show a + b + c' + a = b + c' + (a + a) by abel, add_self, add_zero]
        _ = 0 := by rw [h, add_self]
    · exfalso; apply h2
      apply eq_of_add_eq_zero
      calc a + c' = a + b + c' + b := by
            rw [show a + b + c' + b = a + c' + (b + b) by abel, add_self, add_zero]
        _ = 0 := by rw [h, add_self]
    · exfalso; apply h1
      apply eq_of_add_eq_zero
      calc a + b = a + b + c' + c' := by
            rw [add_assoc (a + b), add_self, add_zero]
        _ = 0 := by rw [h, add_self]
    · rw [h, add_self]

end FullHolantFA9

open FullHolantFA9 in
theorem solution (c : Finset (Fin 3 → ZMod 2) → ℂ) (lam : Sym2 (Fin 3 → ZMod 2) → ℂ)
    (hlam : ∀ p q : Fin 3 → ZMod 2, p ≠ q → lam s(p, q) ≠ 0)
    (hrel : ∀ S : Finset (Fin 3 → ZMod 2), S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      c S + c (symmDiff S {p, q}) =
        if (∑ s ∈ S, s = 0 ∨ ∑ s ∈ S, s = p + q) then lam s(p, q) else 0) :
    ∃ c0 : ℂ, c0 ≠ 0 ∧
      (∀ S : Finset (Fin 3 → ZMod 2), S.card = 4 → c S = if ∑ s ∈ S, s = 0 then c0 else 0) ∧
      (∀ S : Finset (Fin 3 → ZMod 2), S.card = 4 →
        (c S ≠ 0 ↔ ∃ E : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2),
          Module.finrank (ZMod 2) E.direction = 2 ∧ (S : Set (Fin 3 → ZMod 2)) = E)) := by
  have hc0 : c P0 ≠ 0 := by
    rw [plane_val c lam hrel P0 P0_card P0_sum 0 ![1, 0, 0] (by decide) (by decide)]
    exact hlam _ _ (by decide)
  have hval : ∀ S : Finset V, S.card = 4 → c S = if ∑ s ∈ S, s = 0 then c P0 else 0 := by
    intro S hS
    split_ifs with h
    · exact all_planes c lam hrel S hS h
    · exact nonplane_zero c lam hrel S hS h
  refine ⟨c P0, hc0, hval, fun S hS => ?_⟩
  rw [← plane_iff S hS, hval S hS]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => hc0⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
