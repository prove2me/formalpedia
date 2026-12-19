-- Prove2me | solution 1 for DeliberationMatching.distortion_lower_bound_three
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:32.653497+00:00
-- url     : https://prove2.me/submissions/09a91043-1e00-45b5-b57e-db940a2a454e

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
      rw [prefSet, Finset.natCast_card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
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

private lemma direct (lam w : ℝ) (hw : 0 ≤ w) (hlo : 1 - lam ≤ 1 / (2 + w)) :
    ∃ (E : Election (Fin 2) (Fin 2)) (D : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℝ)
      (out : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Prop), IsPseudometric D ∧ Consistent E D ∧
      IsDeliberationOutcome D out ∧ socialCost D 0 = 3 ∧ socialCost D 1 = 1 ∧
        ∀ Mt, IsMatchingSystem E Mt → 0 ∈ protocolWinners E out Mt lam w := by
  classical
  let f : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun v => if v = 0 then 1 else 2)
    (fun c => if c = 0 then 0 else 2)
  let D := fun u v => dist (f u) (f v)
  refine ⟨profile D,D,table D,⟨fun _ => dist_self _, fun _ _ => dist_comm _ _,
    fun _ _ _ => dist_triangle _ _ _⟩, profile_valid D, table_valid D, ?_, ?_, ?_⟩
  · norm_num [socialCost, Fin.sum_univ_succ, vcDist, D, f, Real.dist_eq]
  · norm_num [socialCost, Fin.sum_univ_succ, vcDist, D, f, Real.dist_eq]
  intro Mt hMt c hc
  have h : c = 1 := by omega
  subst c
  left
  have hall : ∀ u v, (profile D).prefers u 1 0 → (profile D).prefers v 0 1 → table D u v 1 0 := by
    intro u v
    fin_cases u <;> fin_cases v <;> norm_num [profile, table, rankBy, vcDist, D, f, Real.dist_eq]
  have hs : (prefSet (profile D) 1 0).card = 1 := by
    apply Nat.cast_injective (R := ℝ)
    rw [prefSet, Finset.natCast_card_filter]
    simp only [Fin.sum_univ_succ]
    norm_num [Fin.sum_univ_succ, profile, rankBy, vcDist, D, f, Real.dist_eq]
  have ht : (prefSet (profile D) 0 1).card = 1 := by
    apply Nat.cast_injective (R := ℝ)
    rw [prefSet, Finset.natCast_card_filter]
    simp only [Fin.sum_univ_succ]
    norm_num [Fin.sum_univ_succ, profile, rankBy, vcDist, D, f, Real.dist_eq]
  rw [(weight_form D Mt hMt 1 0 (by decide) w hall 1 1 hs ht le_rfl).2]
  push_cast
  rw [mul_one, show (1:ℝ) + (1 + w) = 2 + w by ring]
  exact hlo

private lemma sizes (lam w : ℝ) (hlam₁ : 1 / 2 ≤ lam) (hlam₂ : lam ≤ 1)
    (hw : 0 ≤ w) (hlo : 1 / (2 + w) < 1 - lam) :
    ∃ i r : ℕ, i + 5 ≤ r ∧
      1 - lam ≤ ((r:ℝ)+1) / ((r+1:ℝ) + (i + w*i)) ∧
      lam ≤ ((i:ℝ)+1 + w*(i+1)) / ((i:ℝ)+1 + w*(i+1) + r) := by
  let d := 1 + w * (1 - lam)
  have hd : 0 < d := by
    have : 0 ≤ 1 - lam := by linarith
    unfold d; positivity
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 + w)] at hlo
  have gap : 0 < d - 2 * lam := by unfold d; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (6*d / (d - 2*lam))
  rw [div_lt_iff₀ gap] at hn
  let i := ⌊(n:ℝ) * lam / d⌋₊
  have hi : (i:ℝ) * d ≤ n * lam := (le_div_iff₀ hd).mp (Nat.floor_le (by
    have : 0 ≤ lam := by linarith
    positivity))
  have hi' : (n:ℝ)*lam < (i+1:ℝ)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hbig : 2*i + 6 ≤ n := by
    have hh : 2*(i:ℝ) + 6 ≤ n := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [hi,hn]
    exact_mod_cast hh
  let r := n - (i + 1)
  have hr : i + 5 ≤ r := by unfold r; omega
  have he : (n:ℝ) = r + (i+1:ℝ) := by exact_mod_cast (show n = r + (i+1) by unfold r; omega)
  unfold d at hi hi'
  rw [he] at hi hi'
  refine ⟨i,r,hr,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hi]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hi']

theorem solution (lam w : ℝ) (hlam₁ : 1 / 2 ≤ lam) (hlam₂ : lam ≤ 1)
    (hw : 0 ≤ w) (ε : ℝ) (hε : 0 < ε) :
    ∃ (V C : Type) (_ : Fintype V) (_ : Nonempty V) (_ : Fintype C)
      (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (out : V → V → C → C → Prop),
      IsPseudometric D ∧ Consistent E D ∧ IsDeliberationOutcome D out ∧
      ∃ A B : C, 0 < socialCost D B ∧ (3 - ε) * socialCost D B ≤ socialCost D A ∧
        ∀ Mt : C → C → Finset (V × V), IsMatchingSystem E Mt →
          A ∈ protocolWinners E out Mt lam w := by
  rcases le_or_gt (1-lam) (1/(2+w)) with h|h
  · obtain ⟨E,D,out,hd,he,ho,ha,hb,hw'⟩ := direct lam w hw h
    refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, E, D, out, hd, he, ho,
      0, 1, by rw [hb]; norm_num, ?_, hw'⟩
    rw [ha,hb]; linarith
  obtain ⟨i,r,hr,h₁,h₂⟩ := sizes lam w hlam₁ hlam₂ hw h
  have : Nonempty (Voters i r 1) := ⟨.inr (.inr 0)⟩
  obtain ⟨E,D,out,hd,he,ho,A,B,ha,hb,hwin⟩ := example_grid 3 le_rfl i r 1 (by omega) lam w
    (by simpa using h₁) (by simpa using h₂)
  refine ⟨Voters i r 1, Fin 3, inferInstance, this, inferInstance, E, D, out, hd, he, ho,
    A, B, by rw [hb]; positivity, ?_, hwin⟩
  rw [ha,hb]
  push_cast
  have hr' : (i:ℝ) + 5 ≤ r := by exact_mod_cast hr
  nlinarith [(show (0:ℝ) ≤ i by positivity)]
