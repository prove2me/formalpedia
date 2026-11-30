-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.final_batch_region
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:55:44.591278+00:00
-- url     : https://prove2.me/submissions/9f2d5a92-b42c-406a-9236-acdf50aa96ac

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

/-- the objective of a set of pair vertices is at least -47 P, with equality only for all pairs -/
lemma fb_obj {P : ℕ} (X : Finset (TV P)) (hX : ∀ v ∈ X, v.isRight) :
    -47 * (P : ℤ) ≤ (enter X : ℤ) - 32 * X.card ∧
    ((enter X : ℤ) - 32 * X.card = -47 * P → ∀ p : Fin P × Bool, Sum.inr p ∈ X) := by
  have hr : (Sum.inl false : TV P) ∉ X := fun h => by simpa using hX _ h
  have hh : (Sum.inl true : TV P) ∉ X := fun h => by simpa using hX _ h
  -- per-pair contribution
  let g : Fin P → ℤ := fun i =>
    (if Sum.inr (i, true) ∈ X then (17 + (if Sum.inr (i, false) ∈ X then 0 else 101) - 32 : ℤ) else 0) +
    (if Sum.inr (i, false) ∈ X then (0 + (if Sum.inr (i, true) ∈ X then 0 else 101) - 32 : ℤ) else 0)
  have hg : ∀ i, -47 ≤ g i := by
    intro i; simp only [g]; split_ifs <;> norm_num
  have hgeq : ∀ i, g i = -47 → Sum.inr (i, true) ∈ X ∧ Sum.inr (i, false) ∈ X := by
    intro i; simp only [g]; split_ifs <;> simp_all
  -- lower bound: obj ≥ Σ g
  have hsplit : ∀ F : TV P → ℤ, ∑ v ∈ X, F v =
      ∑ i : Fin P, ((if Sum.inr (i, true) ∈ X then F (Sum.inr (i, true)) else 0) +
        (if Sum.inr (i, false) ∈ X then F (Sum.inr (i, false)) else 0)) := by
    intro F
    rw [show ∑ v ∈ X, F v = ∑ v, if v ∈ X then F v else 0 by
      rw [← Finset.sum_filter]; congr 1; ext v; simp]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hr, hh, if_false, add_zero, zero_add]
  have hobj : (enter X : ℤ) - 32 * X.card = ∑ v ∈ X, ((∑ u ∈ Xᶜ, (cap u v : ℤ)) - 32) := by
    unfold enter; push_cast
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have hlow : ∑ i, g i ≤ (enter X : ℤ) - 32 * X.card := by
    rw [hobj, hsplit]
    apply sum_le_sum
    intro i _
    have ha := fb_point X i true hr
    have hb := fb_point X i false hr
    simp only [Bool.not_true, Bool.not_false, cap_r_a, cap_r_b, Nat.cast_ofNat, Nat.cast_zero] at ha hb
    simp only [g]
    split_ifs at ha hb ⊢ <;> linarith
  have hsum : ∑ _i : Fin P, (-47 : ℤ) = -47 * P := by simp; ring
  refine ⟨?_, fun heq p => ?_⟩
  · calc -47 * (P : ℤ) = ∑ _i : Fin P, (-47 : ℤ) := hsum.symm
      _ ≤ ∑ i, g i := sum_le_sum fun i _ => hg i
      _ ≤ _ := hlow
  · have hle : ∑ i, g i ≤ ∑ _i : Fin P, (-47 : ℤ) := by rw [hsum, ← heq]; exact hlow
    have hall : ∀ i ∈ (univ : Finset (Fin P)), g i = -47 := by
      have := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ (univ : Finset (Fin P))) => hg i)).1
        (le_antisymm (sum_le_sum fun i _ => hg i) hle)
      exact fun i hi => (this i hi).symm
    obtain ⟨i, x⟩ := p
    have := hgeq i (hall i (mem_univ i))
    cases x
    · exact this.2
    · exact this.1

end

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- the final batch tests all 2P remaining labels at threshold U = 2L = 32: the single
    -- Lemma 3.1 oracle call returns the region consisting of every remaining label
    C.card = 2 * P ∧ (O ⟨enclosureNetwork R C 32 z, 0, z⟩).shore.erase z = C := by
  intro e G C R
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
  obtain ⟨-, hunion, -, -, -, -, -⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_example P
  simp only [Trace.enter] at hunion
  have hV : G.Valid := by
    intro a ha
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    exact ⟨mem_image_of_mem e (mem_univ u), mem_image_of_mem e (mem_univ v), Nat.cast_nonneg _⟩
  -- the pair vertices and their image C
  let Pv : Finset (Trace.TV P) := (univ : Finset (Fin P × Bool)).image Sum.inr
  have hPvb : Pv = univ.biUnion fun i => ({.inr (i, true), .inr (i, false)} : Finset (Trace.TV P)) := by
    ext v
    rcases v with b | ⟨i, x⟩
    · simp [Pv]
    · cases x <;> simp [Pv]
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
  have hPvcard : Pv.card = 2 * P := by
    rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]; ring
  have hCcard : C.card = 2 * P := by rw [hCimg, card_image_of_injective _ he, hPvcard]
  refine ⟨hCcard, ?_⟩
  -- the oracle call on the pinned graph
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
  have hzR : z ∉ R.vertices := by
    intro h
    rcases mem_insert.1 h with h | h
    · omega
    · have hv := (mem_sdiff.1 h).1
      obtain ⟨v, -, hv⟩ := mem_image.1 hv
      have : e v < 2 * P + 2 := by
        rcases v with b | ⟨i, x⟩
        · cases b <;> simp [e]
        · have := i.isLt; cases x <;> simp [e] <;> omega
      omega
  obtain ⟨-, hEnc, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO R hRV 0
    (mem_insert_self _ _) C (by rw [hRverts]) 32 (by norm_num) z hzR (fun _ => 0)
  set B := (O ⟨enclosureNetwork R C 32 z, 0, z⟩).shore.erase z with hBdef
  have hBC : B ⊆ C := by rw [← hRverts]; exact hEnc.1
  -- objective of C is -47 P
  have hobjC : cut R C - 32 * ((C ∩ C).card : ℝ) = -47 * P := by
    rw [hres' C subset_rfl, inter_self, hCcard, hCimg, hbr, hPvb, hunion, card_univ, Fintype.card_fin]
    push_cast; ring
  have hle : cut R B - 32 * ((C ∩ B).card : ℝ) ≤ -47 * P := by
    have := hEnc.2 C (by rw [hRverts])
    unfold enclosureObjective at this
    rw [hobjC] at this
    exact this
  -- objective of B via its preimage
  set B' := Pv.filter fun v => e v ∈ B
  have hBe : B = B'.image e := by
    ext n
    constructor
    · intro hn
      have := hBC hn
      rw [hCimg] at this
      obtain ⟨v, hv, rfl⟩ := mem_image.1 this
      exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, hn⟩, rfl⟩
    · intro hn
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hn
      exact (mem_filter.1 hv).2
  have hB'right : ∀ v ∈ B', v.isRight := by
    intro v hv
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hv).1
    rfl
  obtain ⟨hlow, heq⟩ := fb_obj B' hB'right
  have hobjB : cut R B - 32 * ((C ∩ B).card : ℝ) =
      (((Trace.enter B' : ℤ) - 32 * B'.card : ℤ) : ℝ) := by
    rw [hres' B hBC, inter_eq_right.2 hBC, hBe, hbr, card_image_of_injective _ he]
    unfold Trace.enter; push_cast; ring
  have hEq : ((Trace.enter B' : ℤ) - 32 * B'.card) = -47 * P := by
    have h1 : (((Trace.enter B' : ℤ) - 32 * B'.card : ℤ) : ℝ) ≤ ((-47 * P : ℤ) : ℝ) := by
      rw [← hobjB]; push_cast; exact hle
    have h2 := Int.cast_le (R := ℝ) |>.mpr hlow
    exact_mod_cast le_antisymm (Int.cast_le.mp h1) hlow
  have hall := heq hEq
  apply Finset.Subset.antisymm hBC
  intro n hn
  rw [hCimg] at hn
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hn
  obtain ⟨p, -, rfl⟩ := mem_image.1 hv
  rw [hBe]
  exact mem_image_of_mem e (hall p)
