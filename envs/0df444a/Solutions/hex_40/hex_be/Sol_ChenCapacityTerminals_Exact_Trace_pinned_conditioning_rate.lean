-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.pinned_conditioning_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:57:28.423313+00:00
-- url     : https://prove2.me/submissions/85b5765a-70b9-4e75-80b8-97c456eb0b23

import Theorems.hex_d0.hex_d8.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_example
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma fb_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- the cut of an image set in the matrix network equals the entering capacity -/
lemma fb_bridge {T : Type} [Fintype T] [DecidableEq T] (e : T → ℕ) (he : Function.Injective e)
    (cap : T → T → ℕ) (X : Finset T) :
    cut ⟨univ.image e, (univ : Finset T).toList.flatMap fun u =>
        (univ : Finset T).toList.map fun v => (⟨e u, e v, (cap u v : ℝ)⟩ : Arc)⟩ (X.image e) =
      ((∑ v ∈ X, ∑ u ∈ Xᶜ, cap u v : ℕ) : ℝ) := by
  unfold cut weight
  rw [fb_list_sum]
  simp only [List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  have hmem : ∀ u, e u ∈ X.image e ↔ u ∈ X := fun u => by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => he hwe ▸ hw, fun h => ⟨u, h, rfl⟩⟩
  have hin : ∀ u, e u ∈ univ.image e \ X.image e ↔ u ∉ X := fun u => by
    rw [mem_sdiff, hmem]; simp
  simp only [Finset.sum_map_toList, hin, hmem]
  push_cast
  rw [Finset.sum_comm]
  have hy : ∀ y, (∑ x, if x ∉ X ∧ y ∈ X then ((cap x y : ℕ) : ℝ) else 0) =
      if y ∈ X then ∑ x ∈ Xᶜ, ((cap x y : ℕ) : ℝ) else 0 := by
    intro y
    split_ifs with hyX
    · rw [← Finset.sum_filter]; congr 1; ext x; simp [hyX]
    · simp [hyX]
  simp_rw [hy]
  rw [← Finset.sum_filter]; congr 1; ext x; simp

section
open ChenCapacityTerminals.Exact.Trace

/-- pointwise: a pair vertex in X receives at least its root arc plus 101 if its partner is outside -/
lemma fb_point {P : ℕ} (X : Finset (Trace.TV P)) (i : Fin P) (x : Bool) (hX : Sum.inl false ∉ X) :
    (cap (Sum.inl false) (Sum.inr (i, x)) : ℤ) + (if Sum.inr (i, !x) ∈ X then 0 else 101) ≤
      ∑ u ∈ Xᶜ, (cap u (Sum.inr (i, x)) : ℤ) := by
  have hr : Sum.inl false ∈ Xᶜ := mem_compl.2 hX
  by_cases hp : (Sum.inr (i, !x) : TV P) ∈ X
  · rw [if_pos hp, add_zero]
    exact single_le_sum (f := fun u => (cap u (Sum.inr (i, x)) : ℤ)) (fun _ _ => Nat.cast_nonneg _) hr
  · rw [if_neg hp]
    have hp' : (Sum.inr (i, !x) : TV P) ∈ Xᶜ := mem_compl.2 hp
    have hne : (Sum.inl false : TV P) ≠ Sum.inr (i, !x) := by simp
    have := sum_le_sum_of_subset_of_nonneg (f := fun u => (cap u (Sum.inr (i, x)) : ℤ))
      (show ({Sum.inl false, Sum.inr (i, !x)} : Finset (TV P)) ⊆ Xᶜ by
        intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
      (fun _ _ _ => Nat.cast_nonneg _)
    rw [sum_pair hne] at this
    have hc : (cap (Sum.inr (i, !x)) (Sum.inr (i, x)) : ℤ) = 101 := by
      rw [cap_pair]; cases x <;> simp
    linarith

/-- per-pair lower bound on the entering capacity of a set of pair vertices -/
lemma sl_lower {P : ℕ} (X : Finset (TV P)) (hX : ∀ v ∈ X, v.isRight) :
    ∑ j : Fin P, ((if Sum.inr (j, true) ∈ X then (17 + (if Sum.inr (j, false) ∈ X then 0 else 101) : ℤ) else 0) +
      (if Sum.inr (j, false) ∈ X then ((if Sum.inr (j, true) ∈ X then 0 else 101) : ℤ) else 0)) ≤
      (enter X : ℤ) := by
  have hr : (Sum.inl false : TV P) ∉ X := fun h => by simpa using hX _ h
  have hh : (Sum.inl true : TV P) ∉ X := fun h => by simpa using hX _ h
  have hsplit : ∀ F : TV P → ℤ, ∑ v ∈ X, F v =
      ∑ i : Fin P, ((if Sum.inr (i, true) ∈ X then F (Sum.inr (i, true)) else 0) +
        (if Sum.inr (i, false) ∈ X then F (Sum.inr (i, false)) else 0)) := by
    intro F
    rw [show ∑ v ∈ X, F v = ∑ v, if v ∈ X then F v else 0 by
      rw [← Finset.sum_filter]; congr 1; ext v; simp]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hr, hh, if_false, add_zero, zero_add]
  have hent : (enter X : ℤ) = ∑ v ∈ X, ∑ u ∈ Xᶜ, (cap u v : ℤ) := by
    unfold enter; push_cast; rfl
  rw [hent, hsplit]
  apply sum_le_sum
  intro i _
  have ha := fb_point X i true hr
  have hb := fb_point X i false hr
  simp only [Bool.not_true, Bool.not_false, cap_r_a, cap_r_b, Nat.cast_ofNat, Nat.cast_zero] at ha hb
  split_ifs at ha hb ⊢ <;> linarith

/-- conditioning of pair-vertex sets: 5 enter ≥ 17 (3|X ∩ a| + 2|X ∩ b|) and 2 enter ≥ 17 |X| -/
lemma pc_bound {P : ℕ} (X : Finset (TV P)) (hX : ∀ v ∈ X, v.isRight) (w : TV P → ℤ)
    (hw : ∀ j : Fin P, w (Sum.inr (j, true)) = 3 ∧ w (Sum.inr (j, false)) = 2) :
    17 * ∑ v ∈ X, w v ≤ 5 * (enter X : ℤ) ∧ 17 * (X.card : ℤ) ≤ 2 * (enter X : ℤ) := by
  have hlow := sl_lower X hX
  have hr : (Sum.inl false : TV P) ∉ X := fun h => by simpa using hX _ h
  have hh : (Sum.inl true : TV P) ∉ X := fun h => by simpa using hX _ h
  have hsplit : ∀ F : TV P → ℤ, ∑ v ∈ X, F v =
      ∑ i : Fin P, ((if Sum.inr (i, true) ∈ X then F (Sum.inr (i, true)) else 0) +
        (if Sum.inr (i, false) ∈ X then F (Sum.inr (i, false)) else 0)) := by
    intro F
    rw [show ∑ v ∈ X, F v = ∑ v, if v ∈ X then F v else 0 by
      rw [← Finset.sum_filter]; congr 1; ext v; simp]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hr, hh, if_false, add_zero, zero_add]
  have hcard : (X.card : ℤ) = ∑ v ∈ X, (1 : ℤ) := by simp
  constructor
  · rw [hsplit w, mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by norm_num))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    obtain ⟨h1, h2⟩ := hw j
    rw [h1, h2]
    by_cases ha : Sum.inr (j, true) ∈ X <;> by_cases hb : Sum.inr (j, false) ∈ X <;>
      simp only [ha, hb, if_true, if_false] <;> norm_num
  · rw [hcard, hsplit (fun _ => 1), mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by norm_num))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases ha : Sum.inr (j, true) ∈ X <;> by_cases hb : Sum.inr (j, false) ∈ X <;>
      simp only [ha, hb, if_true, if_false] <;> norm_num

end

theorem solution (P : ℕ) (hP : 0 < P) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- indegree-plus-one masses of the positive support: a_i has in-arcs from r and b_i, b_i from a_i
    let bm : ℕ → ℕ := fun n => if n % 2 = 0 then 3 else 2
    -- the pinned graph is conditioned at rate 17/5 for these masses, and at rate 17/2 for unit masses ...
    Conditioned R 0 bm (17 / 5) ∧ Conditioned R 0 (fun _ => 1) (17 / 2) ∧
    -- ... and neither rate can be raised: a whole pair has mass 5 (cardinality 2) and cut 17
    (∀ η : ℝ, 17 / 5 < η → ¬ Conditioned R 0 bm η) ∧
    (∀ η : ℝ, 17 / 2 < η → ¬ Conditioned R 0 (fun _ => 1) η) := by
  intro e G C R bm
  have he : Function.Injective e := by
    intro x y hxy
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩ <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hxy
    · cases x <;> cases y <;> simp_all
    · cases x <;> split_ifs at hxy <;> omega
    · cases y <;> split_ifs at hxy <;> omega
    · have : (i : ℕ) = j ∧ x = y := by
        cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [Fin.ext this.1, this.2]
  have hbr := fb_bridge e he Trace.cap
  have hV : G.Valid := by
    intro a ha
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    exact ⟨mem_image_of_mem e (mem_univ u), mem_image_of_mem e (mem_univ v), Nat.cast_nonneg _⟩
  let Pv : Finset (Trace.TV P) := (univ : Finset (Fin P × Bool)).image Sum.inr
  have he0 : ∀ v, e v = 0 ↔ v = Sum.inl false := by
    intro v; rcases v with b | ⟨i, x⟩
    · cases b <;> simp [e]
    · cases x <;> simp [e]
  have he1 : ∀ v, e v = 1 ↔ v = Sum.inl true := by
    intro v; rcases v with b | ⟨i, x⟩
    · cases b <;> simp [e]
    · cases x <;> simp [e] <;> omega
  have hCimg : C = Pv.image e := by
    ext n
    simp only [C, G, mem_sdiff, mem_image, mem_univ, true_and, mem_insert, mem_singleton, Pv]
    constructor
    · rintro ⟨⟨v, rfl⟩, hn⟩
      rcases v with b | p
      · exfalso; cases b
        · exact hn (Or.inl (by simp [e]))
        · exact hn (Or.inr (by simp [e]))
      · exact ⟨Sum.inr p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨p, rfl⟩, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro (h | h)
      · exact absurd ((he0 _).1 h) (by simp)
      · exact absurd ((he1 _).1 h) (by simp)
  have h0C : (0 : ℕ) ∉ C := by simp [C]
  obtain ⟨hres, -, -⟩ := ChenCapacityTerminals.Exact.redirect_restriction G 0 C (fun _ => 0) hV h0C
  have hres' : ∀ X ⊆ C, cut R X = cut G X := hres
  have hRV : R.Valid := by
    intro a ha
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨a', ⟨ha'G, ha'C⟩, rfl⟩ := ha
    refine ⟨?_, mem_insert_of_mem ha'C, (hV a' ha'G).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hRverts : R.vertices \ {0} = C := by
    ext n; simp only [R, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn
      · exact h
    · intro h; exact ⟨Or.inr h, fun h0 => h0C (h0 ▸ h)⟩
  -- every subset of C is the image of its preimage among the pair vertices
  have hpre : ∀ X ⊆ C, X = (Pv.filter fun v => e v ∈ X).image e := by
    intro X hX
    ext n
    constructor
    · intro hn
      have := hX hn
      rw [hCimg] at this
      obtain ⟨v, hv, rfl⟩ := mem_image.1 this
      exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, hn⟩, rfl⟩
    · intro hn
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hn
      exact (mem_filter.1 hv).2
  have hright : ∀ X : Finset ℕ, ∀ v ∈ Pv.filter fun v => e v ∈ X, v.isRight := by
    intro X v hv
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hv).1
    rfl
  have hcutX : ∀ X ⊆ C, cut R X = ((Trace.enter (Pv.filter fun v => e v ∈ X) : ℕ) : ℝ) := by
    intro X hX
    rw [hres' X hX]
    conv_lhs => rw [hpre X hX]
    rw [hbr]; rfl
  -- weights on pair vertices
  let w : Trace.TV P → ℤ := fun v => (bm (e v) : ℤ)
  have hw : ∀ j : Fin P, w (Sum.inr (j, true)) = 3 ∧ w (Sum.inr (j, false)) = 2 := by
    intro j
    have e1 : e (Sum.inr (j, true)) = 2 + 2 * (j : ℕ) := by simp [e]
    have e2 : e (Sum.inr (j, false)) = 3 + 2 * (j : ℕ) := by simp [e]; omega
    simp only [w, bm, e1, e2]
    constructor
    · rw [if_pos (by omega)]; norm_num
    · rw [if_neg (by omega)]; norm_num
  have hmass : ∀ X ⊆ C, (mass bm X : ℤ) = ∑ v ∈ Pv.filter (fun v => e v ∈ X), w v := by
    intro X hX
    unfold mass
    conv_lhs => rw [hpre X hX]
    rw [sum_image (fun a _ b _ h => he h)]
    push_cast; rfl
  have hcardX : ∀ X ⊆ C, (mass (fun _ => 1) X : ℤ) = ((Pv.filter (fun v => e v ∈ X)).card : ℤ) := by
    intro X hX
    unfold mass
    conv_lhs => rw [hpre X hX]
    rw [sum_image (fun a _ b _ h => he h)]
    simp
  have hsubC : ∀ X ⊆ R.vertices \ {0}, X ⊆ C := fun X hX => hRverts ▸ hX
  -- a whole pair: mass 5, cardinality 2, cut 17
  have hpairC : ({2, 3} : Finset ℕ) ⊆ C := by
    intro n hn
    rw [hCimg]
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact mem_image.2 ⟨Sum.inr (⟨0, hP⟩, true), mem_image_of_mem _ (mem_univ _), by simp [e]⟩
    · exact mem_image.2 ⟨Sum.inr (⟨0, hP⟩, false), mem_image_of_mem _ (mem_univ _), by simp [e]⟩
  have hpairImg : ({2, 3} : Finset ℕ) =
      ({Sum.inr (⟨0, hP⟩, true), Sum.inr (⟨0, hP⟩, false)} : Finset (Trace.TV P)).image e := by
    rw [image_insert, image_singleton]; simp [e]
  have hcut17 : cut R {2, 3} = 17 := by
    rw [hres' _ hpairC, hpairImg, hbr]
    obtain ⟨hp17, -, -, -, -, -, -⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_example P
    have := hp17 ⟨0, hP⟩
    unfold Trace.enter at this
    rw [show ({Sum.inr (⟨0, hP⟩, true), Sum.inr (⟨0, hP⟩, false)} : Finset (Trace.TV P))ᶜ =
      univ \ {Sum.inr (⟨0, hP⟩, true), Sum.inr (⟨0, hP⟩, false)} by ext; simp] at this ⊢
    exact_mod_cast this
  have hpairR : ({2, 3} : Finset ℕ) ⊆ R.vertices \ {0} := by rw [hRverts]; exact hpairC
  have hm5 : mass bm {2, 3} = 5 := by unfold mass; simp [bm]
  have hm2 : mass (fun _ => 1) ({2, 3} : Finset ℕ) = 2 := by unfold mass; simp
  refine ⟨fun X hX => ?_, fun X hX => ?_, fun η hη hc => ?_, fun η hη hc => ?_⟩
  · have hXC := hsubC X hX
    have hb := (pc_bound _ (hright X) w hw).1
    rw [← hmass X hXC] at hb
    rw [hcutX X hXC]
    have : ((17 * (mass bm X : ℤ) : ℤ) : ℝ) ≤ ((5 * (Trace.enter (Pv.filter fun v => e v ∈ X) : ℤ) : ℤ) : ℝ) :=
      by exact_mod_cast hb
    push_cast at this
    linarith
  · have hXC := hsubC X hX
    have hb := (pc_bound _ (hright X) w hw).2
    rw [← hcardX X hXC] at hb
    rw [hcutX X hXC]
    have : ((17 * (mass (fun _ => 1) X : ℤ) : ℤ) : ℝ) ≤
        ((2 * (Trace.enter (Pv.filter fun v => e v ∈ X) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    linarith
  · have := hc _ hpairR
    rw [hcut17, hm5] at this
    push_cast at this
    linarith
  · have := hc _ hpairR
    rw [hcut17, hm2] at this
    push_cast at this
    linarith
