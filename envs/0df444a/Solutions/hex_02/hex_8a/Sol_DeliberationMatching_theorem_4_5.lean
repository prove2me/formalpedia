-- Prove2me | solution 1 for DeliberationMatching.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:16.982248+00:00
-- url     : https://prove2.me/submissions/5eb73243-22e6-4917-9720-6efd6a8f2e3a

import Mathlib
import Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol

set_option autoImplicit false

open DeliberationMatching

open PctDistortion
open scoped Classical

private def rankBy {C : Type} [LinearOrder C] (d : C → ℝ) (x y : C) : Prop :=
  d x < d y ∨ d x = d y ∧ x < y

private lemma rankOrder {C : Type} [LinearOrder C] (d : C → ℝ) : IsStrictTotalOrder C (rankBy d) := by
  let f : C → ℝ ×ₗ C := fun x => toLex (d x, x)
  have hf : Function.Injective f := fun _ _ h => congrArg (fun x => (ofLex x).2) h
  have he : rankBy d = (fun x y => f x < f y) := by
    funext x y; simp only [rankBy, f, Prod.Lex.toLex_lt_toLex]
  rw [he]
  exact {
    irrefl := fun i => lt_irrefl _
    trans := fun i j k => lt_trans
    trichotomous := fun i j h g => hf (le_antisymm (le_of_not_gt g) (le_of_not_gt h)) }

private def profile {V C : Type} [LinearOrder C] (D : V ⊕ C → V ⊕ C → ℝ) : Election V C :=
  ⟨fun v => rankBy (vcDist D v), fun _ => rankOrder _⟩

private def table {V C : Type} [LinearOrder C] (D : V ⊕ C → V ⊕ C → ℝ) (u v : V) : C → C → Prop :=
  rankBy (fun c => vcDist D u c + vcDist D v c)

private lemma table_valid {V C : Type} [LinearOrder C] (D : V ⊕ C → V ⊕ C → ℝ) :
    IsDeliberationOutcome D (table D) := by
  refine ⟨?_, ?_, fun _ _ _ _ h => .inl h⟩
  · intro u v x y; simp only [table, rankBy, add_comm]
  · intro u v x y h
    have : IsStrictTotalOrder C (table D u v) := rankOrder _
    exact ⟨fun h => asymm h, fun hh => ((trichotomous_of (table D u v) y x).resolve_left hh).resolve_left h.symm⟩

private lemma profile_valid {V C : Type} [LinearOrder C] (D : V ⊕ C → V ⊕ C → ℝ) :
    Consistent (profile D) D := fun _ _ _ h => h.elim le_of_lt fun he => le_of_eq he.1

private lemma weight_form {V C : Type} [Fintype V] [Nonempty V] [LinearOrder C]
    (D : V ⊕ C → V ⊕ C → ℝ) (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem (profile D) Mt)
    (A B : C) (hne : A ≠ B) (w : ℝ)
    (hall : ∀ u v, (profile D).prefers u A B → (profile D).prefers v B A → table D u v A B)
    (s t : ℕ) (hs : (prefSet (profile D) A B).card = s) (ht : (prefSet (profile D) B A).card = t)
    (hst : s ≤ t) :
    protocolWeight (profile D) (table D) Mt w A B = (s + w*s) / ((s:ℝ) + w*s + t) ∧
    protocolWeight (profile D) (table D) Mt w B A = (t:ℝ) / (t + ((s:ℝ) + w*s)) := by
  classical
  have ha : matchWins (table D) Mt A B = s := by
    obtain ⟨h, -, -, hc⟩ := (hMt A B hne).1
    unfold matchWins
    rw [Finset.filter_true_of_mem (by
      intro p hp
      exact hall p.1 p.2 (h p hp).2.2.1 (h p hp).2.2.2), hc]
    exact (congrArg₂ min hs ht).trans (min_eq_left hst)
  have hb : matchWins (table D) Mt B A = 0 := by
    have h := (hMt B A hne.symm).1.1
    unfold matchWins
    rw [Finset.filter_false_of_mem (by
      intro p hp
      have hu := hall p.2 p.1 (h p hp).2.2.2 (h p hp).2.2.1
      exact ((table_valid D).2.1 p.1 p.2 A B hne).mp (((table_valid D).1 p.2 p.1 A B).mp hu)),
      Finset.card_empty]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [protocolWeight, score, hs, ht, ha, hb, Nat.cast_zero, mul_zero, add_zero, ← add_div,
    div_div_div_cancel_right₀ hn, and_self]

private abbrev Voters (i r k : ℕ) := Fin i ⊕ Fin r ⊕ Fin k

private noncomputable def grid {α : Type} (f : α → ℝ × ℝ) (x y : α) : ℝ :=
  dist (f x).1 (f y).1 + dist (f x).2 (f y).2

private lemma grid_metric {α : Type} (f : α → ℝ × ℝ) : IsPseudometric (grid f) := by
  refine ⟨fun x => by simp [grid], fun x y => by simp only [grid, dist_comm], ?_⟩
  intro x y z
  unfold grid
  linarith [dist_triangle (f x).1 (f y).1 (f z).1, dist_triangle (f x).2 (f y).2 (f z).2]

set_option maxHeartbeats 900000 in
private lemma example_grid (m : ℕ) (hm : 3 ≤ m) (i r k : ℕ) [Nonempty (Voters i r k)]
    (hsize : i + k ≤ r) (lam w : ℝ)
    (hlo : 1 - lam ≤ ((r:ℝ)+k) / ((r+k:ℝ) + (i + w*i)))
    (hhi : lam ≤ ((i:ℝ)+k + w*(i+k)) / ((i:ℝ)+k + w*(i+k) + r)) :
    ∃ (E : Election (Voters i r k) (Fin m))
      (D : Voters i r k ⊕ Fin m → Voters i r k ⊕ Fin m → ℝ)
      (out : Voters i r k → Voters i r k → Fin m → Fin m → Prop),
      IsPseudometric D ∧ Consistent E D ∧ IsDeliberationOutcome D out ∧
      ∃ A B : Fin m, socialCost D A = 2 * i + r + k ∧ socialCost D B = i + 2 * k ∧
        ∀ Mt : Fin m → Fin m → Finset (Voters i r k × Voters i r k), IsMatchingSystem E Mt →
          A ∈ protocolWinners E out Mt lam w := by
  classical
  let A : Fin m := ⟨0, by omega⟩
  let I : Fin m := ⟨1, by omega⟩
  let B : Fin m := ⟨2, by omega⟩
  have hai : A < I := show 0 < 1 from by decide
  have hib : I < B := show 1 < 2 from by decide
  let f : Voters i r k ⊕ Fin m → ℝ × ℝ := Sum.elim
    (Sum.elim (fun _ => (1,1)) (Sum.elim (fun _ => (1,0)) (fun _ => (0,1))))
    (fun c => if c = A then (0,0) else if c = I then (1,1) else (1,0))
  let D := grid f
  refine ⟨profile D, D, table D, grid_metric f, profile_valid D, table_valid D, A, B, ?_, ?_, ?_⟩
  · norm_num [socialCost, Fintype.sum_sum_type, vcDist, D, grid, f, Real.dist_eq]; ring
  · norm_num [socialCost, Fintype.sum_sum_type, vcDist, D, grid, f, Real.dist_eq,
      hib.ne', (hai.trans hib).ne'] <;> ring
  intro Mt hMt c hc
  have hAI : 1 - lam ≤ protocolWeight (profile D) (table D) Mt w A I := by
    have h : ∀ u v, (profile D).prefers u I A → (profile D).prefers v A I → table D u v I A := by
      rintro (u|u|u) (v|v|v) <;>
        norm_num [profile, table, rankBy, vcDist, D, grid, f, Real.dist_eq, hai.ne', hai, hai.not_gt]
    have hs : (prefSet (profile D) I A).card = i := by
      apply Nat.cast_injective (R := ℝ)
      rw [prefSet, Finset.natCast_card_filter, Fintype.sum_sum_type]
      norm_num [profile, rankBy, vcDist, D, grid, f, Real.dist_eq, Fintype.sum_sum_type,
        hai.ne', hai, hai.not_gt]
    have ht : (prefSet (profile D) A I).card = r + k := by
      apply Nat.cast_injective (R := ℝ)
      rw [prefSet, Finset.natCast_card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
      norm_num [profile, rankBy, vcDist, D, grid, f, Real.dist_eq, Fintype.sum_sum_type, hai.ne', hai]
    rw [(weight_form D Mt hMt I A hai.ne' w h i (r+k) hs ht (by omega)).2, Nat.cast_add]
    exact hlo
  by_cases hci : c = I
  · subst c; exact Or.inl hAI
  have hic : I < c := by
    have h0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
    have h1 : c.val ≠ 1 := fun h => hci (Fin.ext h)
    change 1 < c.val
    omega
  refine Or.inr ⟨I, hai.ne', Ne.symm hci, hAI, ?_⟩
  have h : ∀ u v, (profile D).prefers u I c → (profile D).prefers v c I → table D u v I c := by
    rintro (u|u|u) (v|v|v) <;>
      norm_num [profile, table, rankBy, vcDist, D, grid, f, Real.dist_eq, hai.ne', hc, hci, hic]
  have hs : (prefSet (profile D) I c).card = i + k := by
    apply Nat.cast_injective (R := ℝ)
    rw [prefSet, Finset.natCast_card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    norm_num [profile, rankBy, vcDist, D, grid, f, Real.dist_eq, Fintype.sum_sum_type, hai.ne', hc, hci]
  have ht : (prefSet (profile D) c I).card = r := by
    apply Nat.cast_injective (R := ℝ)
    rw [prefSet, Finset.natCast_card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    norm_num [profile, rankBy, vcDist, D, grid, f, Real.dist_eq, Fintype.sum_sum_type, hai.ne', hc, hci]
  rw [(weight_form D Mt hMt I c hic.ne w h (i+k) r hs ht hsize).1, Nat.cast_add]
  exact hhi

private lemma max_exists {V C : Type} [Fintype V] (E : Election V C) (A B : C) :
    ∃ M, IsMaxMatching E A B M := by
  classical
  let S := prefSet E A B
  let T := prefSet E B A
  let k := min S.card T.card
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin k) ≤ S.card by rw [Fintype.card_fin]; exact min_le_left _ _)
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin k) ≤ T.card by rw [Fintype.card_fin]; exact min_le_right _ _)
  let e : Fin k → V × V := fun i => (f i, g i)
  have he : Function.Injective e := fun i j hij => f.injective (congrArg Prod.fst hij)
  refine ⟨Finset.univ.image e, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have ha : f i ∈ S := hf ⟨i, rfl⟩
    have hb : g i ∈ T := hg ⟨i, rfl⟩
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp ha).2,
      (Finset.mem_filter.mp hb).2⟩
  · intro p hp q hq h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg e (f.injective h)
  · intro p hp q hq h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg e (g.injective h)
  · rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
    rfl

private lemma matching_system {V C : Type} [Fintype V] [LinearOrder C] (E : Election V C) :
    ∃ Mt, IsMatchingSystem E Mt := by
  classical
  choose M hM using max_exists E
  have sw (A B : C) : IsMaxMatching E A B ((M B A).image Prod.swap) := by
    obtain ⟨h, hi, hj, hc⟩ := hM B A
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hu,hv,ha,hb⟩ := h q hq
      exact ⟨hv,hu,hb,ha⟩
    · intro p hp q hq he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      exact congrArg Prod.swap (hj u hu v hv he)
    · intro p hp q hq he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      exact congrArg Prod.swap (hi u hu v hv he)
    · rw [Finset.card_image_of_injective _ Prod.swap_injective, hc, min_comm]
  refine ⟨fun a b => if a < b then M a b else (M b a).image Prod.swap, ?_⟩
  intro a b hab
  rcases lt_or_gt_of_ne hab with h|h
  · simp only [h, h.not_gt, if_true, if_false]; exact ⟨hM a b, trivial⟩
  · simp only [h, h.not_gt, if_true, if_false]
    refine ⟨sw a b, ?_⟩
    simp [Finset.image_image, Function.comp_def]

theorem solution (m : ℕ) (hm : 3 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (E : Election V (Fin m)) (D : V ⊕ Fin m → V ⊕ Fin m → ℝ) (out : V → V → Fin m → Fin m → Prop)
      (Mt : Fin m → Fin m → Finset (V × V)),
      IsPseudometric D ∧ Consistent E D ∧ IsDeliberationOutcome D out ∧ IsMatchingSystem E Mt ∧
      ∃ A B : Fin m, A ∈ protocolWinners E out Mt (1 / 2) 1 ∧ 0 < socialCost D B ∧
        4 * socialCost D B ≤ socialCost D A := by
  obtain ⟨E,D,out,hd,he,ho,A,B,ha,hb,h⟩ := example_grid m hm 1 2 0 (by decide) (1/2) 1
    (by norm_num) (by norm_num)
  obtain ⟨Mt, ht⟩ := matching_system E
  exact ⟨Voters 1 2 0, inferInstance, inferInstance, E, D, out, Mt, hd, he, ho, ht,
    A, B, h Mt ht, by norm_num [hb], by norm_num [ha,hb]⟩
