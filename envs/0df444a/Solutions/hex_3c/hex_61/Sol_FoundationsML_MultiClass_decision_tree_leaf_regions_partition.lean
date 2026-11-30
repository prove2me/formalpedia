-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_leaf_regions_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:08:39.732403+00:00
-- url     : https://prove2.me/submissions/43545c11-bc5a-4cd2-ab01-84a842c57f2e

import Definitions.hex_d2.hex_88.Def_FoundationsML_MultiClass_ThresholdTree

open FoundationsML.MultiClass FoundationsML.MultiClass.ThresholdTree

variable {N : ℕ} {Y : Type}

lemma dtp_region_true (i : Fin N) (a : ℝ) (l r : ThresholdTree N Y) (p : List Bool) :
    region (ThresholdTree.node i a l r) (true :: p) = {x | x i ≤ a} ∩ region r p := by
  ext x
  simp only [region, route, Set.mem_setOf_eq, Set.mem_inter_iff]
  split_ifs with h <;> simp [h]

lemma dtp_region_false (i : Fin N) (a : ℝ) (l r : ThresholdTree N Y) (p : List Bool) :
    region (ThresholdTree.node i a l r) (false :: p) = {x | ¬ x i ≤ a} ∩ region l p := by
  ext x
  simp only [region, route, Set.mem_setOf_eq, Set.mem_inter_iff]
  split_ifs with h <;> simp [h]

lemma dtp_route_mem : ∀ (t : ThresholdTree N Y) (x : Fin N → ℝ), route t x ∈ leafPaths t
  | ThresholdTree.leaf _, x => by simp [route, leafPaths]
  | ThresholdTree.node i a l r, x => by
      simp only [route, leafPaths]
      split_ifs
      · exact List.mem_append_left _ (List.mem_map_of_mem (dtp_route_mem r x))
      · exact List.mem_append_right _ (List.mem_map_of_mem (dtp_route_mem l x))

lemma dtp_nodup : ∀ t : ThresholdTree N Y, (leafPaths t).Nodup
  | ThresholdTree.leaf _ => by simp [leafPaths]
  | ThresholdTree.node i a l r => by
      simp only [leafPaths]
      rw [List.nodup_append]
      refine ⟨(dtp_nodup r).map (fun _ _ h => (List.cons_injective h)),
        (dtp_nodup l).map (fun _ _ h => (List.cons_injective h)), ?_⟩
      intro u hu v hv huv
      simp only [List.mem_map] at hu hv
      obtain ⟨u', _, rfl⟩ := hu
      obtain ⟨v', _, rfl⟩ := hv
      simp at huv

def boxSet (lo hi : Fin N → EReal) : Set (Fin N → ℝ) :=
  {x | ∀ j, lo j < (x j : EReal) ∧ (x j : EReal) ≤ hi j}

lemma dtp_box : ∀ (t : ThresholdTree N Y) (p : List Bool), p ∈ leafPaths t →
    ∃ lo hi : Fin N → EReal, region t p = boxSet lo hi
  | ThresholdTree.leaf _, p, hp => by
      simp only [leafPaths, List.mem_singleton] at hp
      subst hp
      refine ⟨fun _ => ⊥, fun _ => ⊤, ?_⟩
      ext x; simp [region, route, boxSet, EReal.bot_lt_coe]
  | ThresholdTree.node i a l r, p, hp => by
      simp only [leafPaths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
      · obtain ⟨lo, hi, h⟩ := dtp_box r p' hp'
        refine ⟨lo, Function.update hi i (min (hi i) a), ?_⟩
        rw [dtp_region_true, h]
        ext x
        simp only [boxSet, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hxa, hx⟩ j
          by_cases hj : j = i
          · subst hj; simp only [Function.update_self]
            exact ⟨(hx j).1, le_min (hx j).2 (by exact_mod_cast hxa)⟩
          · simp only [Function.update_of_ne hj]; exact hx j
        · intro hx
          refine ⟨?_, fun j => ?_⟩
          · have := (hx i).2; simp only [Function.update_self] at this
            exact_mod_cast (le_min_iff.1 this).2
          · by_cases hj : j = i
            · subst hj; have := hx j; simp only [Function.update_self] at this
              exact ⟨this.1, (le_min_iff.1 this.2).1⟩
            · have := hx j; simp only [Function.update_of_ne hj] at this; exact this
      · obtain ⟨lo, hi, h⟩ := dtp_box l p' hp'
        refine ⟨Function.update lo i (max (lo i) a), hi, ?_⟩
        rw [dtp_region_false, h]
        ext x
        simp only [boxSet, Set.mem_inter_iff, Set.mem_setOf_eq, not_le]
        constructor
        · rintro ⟨hxa, hx⟩ j
          by_cases hj : j = i
          · subst hj; simp only [Function.update_self]
            exact ⟨max_lt (hx j).1 (by exact_mod_cast hxa), (hx j).2⟩
          · simp only [Function.update_of_ne hj]; exact hx j
        · intro hx
          refine ⟨?_, fun j => ?_⟩
          · have := (hx i).1; simp only [Function.update_self] at this
            exact_mod_cast (max_lt_iff.1 this).2
          · by_cases hj : j = i
            · subst hj; have := hx j; simp only [Function.update_self] at this
              exact ⟨(max_lt_iff.1 this.1).1, this.2⟩
            · have := hx j; simp only [Function.update_of_ne hj] at this; exact this

lemma dtp_predict : ∀ (t : ThresholdTree N Y) (p : List Bool) (x x' : Fin N → ℝ),
    x ∈ region t p → x' ∈ region t p → predict t x = predict t x'
  | ThresholdTree.leaf _, _, _, _, _, _ => rfl
  | ThresholdTree.node i a l r, p, x, x', hx, hx' => by
      simp only [region, route, Set.mem_setOf_eq] at hx hx'
      simp only [predict]
      split_ifs at hx hx' ⊢ with h1 h2 h2
      · subst hx; exact dtp_predict r _ x x' rfl (List.cons_injective hx'.symm).symm
      · subst hx; simp at hx'
      · subst hx; simp at hx'
      · subst hx; exact dtp_predict l _ x x' rfl (List.cons_injective hx'.symm).symm

theorem solution {N : ℕ} {Y : Type} (t : ThresholdTree N Y) :
    (∀ x, t.route x ∈ t.leafPaths) ∧ t.leafPaths.Nodup ∧
    (∀ p ∈ t.leafPaths, ∀ q ∈ t.leafPaths, p ≠ q → Disjoint (t.region p) (t.region q)) ∧
    (⋃ p ∈ t.leafPaths, t.region p) = Set.univ ∧
    (∀ p ∈ t.leafPaths, ∃ lo hi : Fin N → EReal,
      t.region p = {x | ∀ i, lo i < (x i : EReal) ∧ (x i : EReal) ≤ hi i}) ∧
    (∀ p ∈ t.leafPaths, ∀ x ∈ t.region p, ∀ x' ∈ t.region p, t.predict x = t.predict x') := by
  refine ⟨dtp_route_mem t, dtp_nodup t, ?_, ?_, fun p hp => dtp_box t p hp,
    fun p _ x hx x' hx' => dtp_predict t p x x' hx hx'⟩
  · intro p _ q _ hpq
    rw [Set.disjoint_left]
    intro x hxp hxq
    exact hpq (hxp.symm.trans hxq)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨route t x, dtp_route_mem t x, rfl⟩
