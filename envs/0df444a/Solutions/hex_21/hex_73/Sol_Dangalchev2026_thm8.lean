-- Prove2me | solution 1 for Dangalchev2026.thm8
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T13:39:46.216479+00:00
-- url     : https://prove2.me/submissions/fe7daf9f-7394-4c52-9bf9-0d64bc9660fc

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_42.hex_37.Thm_Dangalchev2026_thm6
import Theorems.hex_ce.hex_b0.Thm_Dangalchev2026_star_prism_add_R0Rk
import Mathlib

/-!
# Theorem 8 of Dangalchev (2026): additional closeness of the star prism

Let `G = compPrism (star n)` and `C = closeness G`.  The non-edges of `G` fall into
five families, with the following gains when the edge is added:

* `R_0 R_k` (`k ≠ 0`): `(n+1)/4` (the imported `star_prism_add_R0Rk`);
* `L_0 R_k` and `L_k R_0` (`k ≠ 0`): `3/4`;
* `L_i R_j` and `L_i L_j` (`i,j ≠ 0`, `i ≠ j`): `1/2`.

The lemmas `closeness_add_far`, `closeness_add_L0Rk` and `closeness_add_LkR0` prove these
values by a pointwise comparison of the `weight` of the old and new distances.  For
`n ≥ 3` the largest gain is `(n+1)/4`, attained at `R_0 R_1`, whence
`additional G = C + (n+1)/4 = (5n² - n + 2)/4` using `thm6`.
-/

namespace Dangalchev2026
namespace Thm8Aux

open SimpleGraph
variable {n : ℕ} [NeZero n]

/-- The star prism `S_n \bar S_n`. -/
abbrev KS (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) := compPrism (star n)

lemma weight_zero : weight (0 : ℕ∞) = 1 := by norm_num [weight]
lemma weight_one : weight 1 = (1/2 : ℚ) := by norm_num [weight]
lemma weight_two : weight 2 = (1/4 : ℚ) := by norm_num [weight]
lemma weight_three : weight 3 = (1/8 : ℚ) := by norm_num [weight]

lemma edist_le_two {W : Type*} {H : SimpleGraph W} {x y z : W} (h1 : H.Adj x y) (h2 : H.Adj y z) :
    H.edist x z ≤ 2 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans (by simp)

lemma edist_le_three {W : Type*} {H : SimpleGraph W} {x y z w : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) : H.edist x w ≤ 3 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))).trans (by simp)

lemma two_le_edist {W : Type*} {H : SimpleGraph W} {x y : W} (hne : x ≠ y) (hadj : ¬ H.Adj x y) :
    2 ≤ H.edist x y := by
  by_contra h
  rw [not_le] at h
  lift H.edist x y to ℕ using h.ne_top with k hk
  have : k < 2 := by exact_mod_cast h
  interval_cases k
  · exact hne (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact hadj (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm)

lemma edist_le_of_le {V : Type*} {G H : SimpleGraph V} (h : H ≤ G) (u v : V) :
    G.edist u v ≤ H.edist u v := by
  by_cases hr : H.edist u v = ⊤
  · simp [hr]
  · obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top hr
    rw [← hp]
    simpa using edist_le (p.map (SimpleGraph.Hom.ofLE h))

lemma star_adj {i j : Fin n} : (star n).Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  rw [Dangalchev2026.star, starGraph_adj]

lemma KS_adj_inl_inl {i j : Fin n} :
    (KS n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  simp [KS, compPrism, prismAdj, star_adj]

lemma KS_adj_inl_inr {i j : Fin n} : (KS n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  simp [KS, compPrism, prismAdj]

lemma KS_adj_inr_inl {i j : Fin n} : (KS n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by
  simp [KS, compPrism, prismAdj]

lemma KS_adj_inr_inr {i j : Fin n} :
    (KS n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 := by
  simp [KS, compPrism, Dangalchev2026.prismAdj, star_adj]
  tauto


open SimpleGraph
variable {n : ℕ} [NeZero n]

lemma KS_neighbors_center {w : Fin n ⊕ Fin n} :
    (KS n).Adj (Sum.inr 0) w ↔ w = Sum.inl 0 := by
  cases w with
  | inl k =>
    rw [KS_adj_inr_inl]
    simp only [Sum.inl.injEq]
    exact eq_comm
  | inr k =>
    rw [KS_adj_inr_inr]
    simp

lemma KS_edist_inl_inl (i j : Fin n) :
    (KS n).edist (Sum.inl i) (Sum.inl j) =
      if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]; simp
  · rw [if_neg hij]
    by_cases h0 : i = 0 ∨ j = 0
    · rw [if_pos h0]
      exact edist_eq_one_iff_adj.2 ((KS_adj_inl_inl).2 ⟨hij, h0⟩)
    · rw [if_neg h0]
      have hi : i ≠ 0 := fun h => h0 (Or.inl h)
      have hj : j ≠ 0 := fun h => h0 (Or.inr h)
      have hH : ¬ (KS n).Adj (Sum.inl i) (Sum.inl j) := by
        rw [KS_adj_inl_inl]
        rintro ⟨-, h⟩
        exact h0 h
      refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inl j)
        (by simp [Sum.inl.injEq, hij]) hH)
      exact edist_le_two (H := KS n) (y := Sum.inl 0)
        (by rw [KS_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
        (by rw [KS_adj_inl_inl]; exact ⟨fun h => hj h.symm, Or.inl rfl⟩)

lemma KS_edist_inl_inr (i j : Fin n) :
    (KS n).edist (Sum.inl i) (Sum.inr j) = if i = j then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    exact edist_eq_one_iff_adj.2 ((KS_adj_inl_inr).2 hij)
  · rw [if_neg hij]
    have hH : ¬ (KS n).Adj (Sum.inl i) (Sum.inr j) := by
      rw [KS_adj_inl_inr]; exact hij
    refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inr j)
      (by simp [Sum.inl.injEq, hij]) hH)
    by_cases hi : i = 0
    · subst hi
      exact edist_le_two (H := KS n) (y := Sum.inl j)
        (by rw [KS_adj_inl_inl]; exact ⟨hij, Or.inl rfl⟩)
        ((KS_adj_inl_inr).2 rfl)
    · by_cases hj : j = 0
      · subst hj
        exact edist_le_two (H := KS n) (y := Sum.inl 0)
          (by rw [KS_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
          ((KS_adj_inl_inr).2 rfl)
      · exact edist_le_two (H := KS n) (y := Sum.inr i)
          ((KS_adj_inl_inr).2 rfl)
          ((KS_adj_inr_inr).2 ⟨hij, hi, hj⟩)

lemma KS_edist_inr_inr (i j : Fin n) :
    (KS n).edist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else if i = 0 ∨ j = 0 then 3 else 1 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]; simp
  · rw [if_neg hij]
    by_cases h0 : i = 0 ∨ j = 0
    · rw [if_pos h0]
      have hH : ¬ (KS n).Adj (Sum.inr i) (Sum.inr j) := by
        rw [KS_adj_inr_inr]
        rintro ⟨-, hi, hj⟩
        exact h0.elim hi hj
      refine le_antisymm ?_ ?_
      · rcases h0 with hi0 | hj0
        · subst hi0
          have hj : j ≠ 0 := fun h => hij (by simp [h])
          exact edist_le_three (H := KS n)
            ((KS_adj_inr_inl).2 rfl)
            (by rw [KS_adj_inl_inl]; exact ⟨fun h => hj h.symm, Or.inl rfl⟩)
            ((KS_adj_inl_inr).2 rfl)
        · subst hj0
          have hi : i ≠ 0 := fun h => hij (by simp [h])
          exact edist_le_three (H := KS n)
            ((KS_adj_inr_inl).2 rfl)
            (by rw [KS_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
            ((KS_adj_inl_inr).2 rfl)
      · have hgt : 2 < (KS n).edist (Sum.inr i) (Sum.inr j) := by
          rw [two_lt_edist_iff]
          refine ⟨by simp [Sum.inr.injEq, hij], hH, ?_⟩
          rw [← Set.not_nonempty_iff_eq_empty]
          rintro ⟨w, hw⟩
          rw [mem_commonNeighbors] at hw
          obtain ⟨h1, h2⟩ := hw
          rcases h0 with hi0 | hj0
          · subst hi0
            have hj : j ≠ 0 := fun h => hij (by simp [h])
            rw [KS_neighbors_center] at h1
            subst w
            rw [KS_adj_inr_inl] at h2
            exact hj h2
          · subst hj0
            have hi : i ≠ 0 := fun h => hij (by simp [h])
            rw [KS_neighbors_center] at h2
            subst w
            rw [KS_adj_inr_inl] at h1
            exact hi h1
        rw [show (3:ℕ∞) = 2+1 by norm_num]
        exact Order.add_one_le_of_lt hgt
    · rw [if_neg h0]
      have hi : i ≠ 0 := fun h => h0 (Or.inl h)
      have hj : j ≠ 0 := fun h => h0 (Or.inr h)
      exact edist_eq_one_iff_adj.2 ((KS_adj_inr_inr).2 ⟨hij, hi, hj⟩)


open SimpleGraph
variable {n : ℕ} [NeZero n]

lemma edist_sup_fromEdgeSet_of_le_two {V : Type*} {G : SimpleGraph V} {x y u v : V}
    (hne : s(u, v) ≠ s(x, y)) (h2 : G.edist u v ≤ 2) :
    (G ⊔ fromEdgeSet {s(x, y)}).edist u v = G.edist u v := by
  have hle : (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≤ G.edist u v :=
    edist_le_of_le (by simp) u v
  have hAdj : (G ⊔ fromEdgeSet {s(x, y)}).Adj u v ↔ G.Adj u v := by
    rw [sup_adj, fromEdgeSet_adj]
    constructor
    · rintro (h | ⟨hmem, -⟩)
      · exact h
      · simp only [Set.mem_singleton_iff] at hmem
        exact absurd hmem hne
    · exact Or.inl
  rcases lt_or_eq_of_le h2 with hlt | heq
  · lift G.edist u v to ℕ using ne_top_of_lt hlt with k hk
    have hk2 : k < 2 := by exact_mod_cast hlt
    interval_cases k
    · have huv : u = v := SimpleGraph.edist_eq_zero_iff.1 hk.symm
      subst huv
      simp
    · have hadj : G.Adj u v := SimpleGraph.edist_eq_one_iff_adj.1 hk.symm
      have hh : (G ⊔ fromEdgeSet {s(x, y)}).edist u v = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.2 (hAdj.2 hadj)
      rw [hh]
      simpa using hk
  · rw [heq]
    have hHle : (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≤ 2 := by simpa [heq] using hle
    have hne0 : (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≠ 0 := by
      intro h
      have huv : u = v := SimpleGraph.edist_eq_zero_iff.1 h
      subst huv
      simp at heq
    have hne1 : (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≠ 1 := by
      intro h
      have hadj := SimpleGraph.edist_eq_one_iff_adj.1 h
      have hG : G.Adj u v := hAdj.1 hadj
      rw [SimpleGraph.edist_eq_one_iff_adj.2 hG] at heq
      norm_num at heq
    have hnotle1 : ¬ (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≤ 1 := by
      intro h1
      rcases (SimpleGraph.edist_le_one_iff_adj_or_eq).1 h1 with hadj | huv
      · exact hne1 (SimpleGraph.edist_eq_one_iff_adj.2 hadj)
      · exact hne0 (by rw [huv]; simp)
    have hge2 : 2 ≤ (G ⊔ fromEdgeSet {s(x, y)}).edist u v := by
      have hlt : 1 < (G ⊔ fromEdgeSet {s(x, y)}).edist u v := not_le.1 hnotle1
      rw [show (2:ℕ∞) = 1+1 by norm_num]
      exact Order.add_one_le_of_lt hlt
    exact le_antisymm hHle hge2

lemma sum_delta_pair {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y) (c : ℚ) :
    ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0 : ℚ) = c := by
  have hrow : ∀ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0) =
      if u = x then c else 0 := by
    intro u
    by_cases hux : u = x
    · subst hux
      rw [if_pos rfl]
      simp only [true_and]
      have hmem : y ∈ Finset.univ.erase u :=
        Finset.mem_erase.2 ⟨fun h => hxy h.symm, Finset.mem_univ y⟩
      rw [Finset.sum_ite_eq', if_pos hmem]
    · rw [if_neg hux]
      exact Finset.sum_eq_zero fun v hv => by simp [hux]
  calc ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0 : ℚ)
      = ∑ u : α, (if u = x then c else 0) := Finset.sum_congr rfl fun u _ => hrow u
    _ = c := by rw [Finset.sum_ite_eq']; simp


open SimpleGraph
variable {n : ℕ} [NeZero n]

lemma add_adj {G : SimpleGraph (Fin n ⊕ Fin n)} {x y u v : Fin n ⊕ Fin n} (hxy : x ≠ y) :
    (G ⊔ fromEdgeSet {s(x, y)}).Adj u v ↔ G.Adj u v ∨ s(u, v) = s(x, y) := by
  rw [sup_adj, fromEdgeSet_adj]
  constructor
  · rintro (h | ⟨hmem, -⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hmem)
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨by simpa using h, ?_⟩
      intro huv
      subst huv
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hxy (h1.symm.trans h2)
      · exact hxy (h1.symm.trans h2).symm


open SimpleGraph
variable {n : ℕ} [NeZero n]

lemma KS_edist_inr_inl (i j : Fin n) :
    (KS n).edist (Sum.inr i) (Sum.inl j) = if i = j then 1 else 2 := by
  rw [SimpleGraph.edist_comm, KS_edist_inl_inr]
  simp [eq_comm]

lemma KS_edist_le_three (u v : Fin n ⊕ Fin n) : (KS n).edist u v ≤ 3 := by
  rcases u with i | i <;> rcases v with j | j
  · rw [KS_edist_inl_inl]; split_ifs <;> norm_num
  · rw [KS_edist_inl_inr]; split_ifs <;> norm_num
  · rw [KS_edist_inr_inl]; split_ifs <;> norm_num
  · rw [KS_edist_inr_inr]; split_ifs <;> norm_num

lemma le_two_of_le_three_ne_three {d : ℕ∞} (h3 : d ≤ 3) (hne : d ≠ 3) : d ≤ 2 := by
  have hlt : d < 3 := lt_of_le_of_ne h3 hne
  have h3eq : (3 : ℕ∞) = 2 + 1 := by norm_num
  rw [h3eq] at hlt
  exact (ENat.lt_add_one_iff (by norm_num : (2 : ℕ∞) ≠ ⊤)).1 hlt

lemma KS_edist_eq_three_iff {u v : Fin n ⊕ Fin n} :
    (KS n).edist u v = 3 ↔
      ∃ m : Fin n, m ≠ 0 ∧
        ((u = Sum.inr 0 ∧ v = Sum.inr m) ∨ (u = Sum.inr m ∧ v = Sum.inr 0)) := by
  constructor
  · intro h
    rcases u with i | i <;> rcases v with j | j
    · rw [KS_edist_inl_inl] at h
      split_ifs at h <;> norm_num at h
    · rw [KS_edist_inl_inr] at h
      split_ifs at h <;> norm_num at h
    · rw [KS_edist_inr_inl] at h
      split_ifs at h <;> norm_num at h
    · rw [KS_edist_inr_inr] at h
      by_cases hij : i = j
      · rw [if_pos hij] at h; norm_num at h
      · rw [if_neg hij] at h
        by_cases h0 : i = 0 ∨ j = 0
        · rw [if_pos h0] at h
          rcases h0 with hi0 | hj0
          · subst hi0
            exact ⟨j, fun h => hij h.symm, Or.inl ⟨rfl, rfl⟩⟩
          · subst hj0
            exact ⟨i, hij, Or.inr ⟨rfl, rfl⟩⟩
        · rw [if_neg h0] at h; norm_num at h
  · rintro ⟨m, hm, hm1 | hm2⟩
    · obtain ⟨rfl, rfl⟩ := hm1
      rw [KS_edist_inr_inr]
      rw [if_neg (show ¬ (0 : Fin n) = m from fun h => hm h.symm), if_pos (Or.inl rfl)]
    · obtain ⟨rfl, rfl⟩ := hm2
      rw [KS_edist_inr_inr]
      rw [if_neg (show ¬ (m : Fin n) = 0 from hm), if_pos (Or.inr rfl)]


open SimpleGraph
variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 1000000 in
lemma edist_R0_Rm_sup_far {x y : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (hxL : x ≠ Sum.inl 0) (hxR : x ≠ Sum.inr 0)
    (hyL : y ≠ Sum.inl 0) (hyR : y ≠ Sum.inr 0)
    {m : Fin n} (hm : m ≠ 0) :
    (KS n ⊔ fromEdgeSet {s(x, y)}).edist (Sum.inr 0) (Sum.inr m) = 3 := by
  let H := KS n ⊔ fromEdgeSet {s(x, y)}
  have hG : (KS n).edist (Sum.inr 0) (Sum.inr m) = 3 := by
    rw [KS_edist_inr_inr]
    rw [if_neg (show ¬ (0 : Fin n) = m from fun h => hm h.symm), if_pos (Or.inl rfl)]
  have hle : H.edist (Sum.inr 0) (Sum.inr m) ≤ 3 := by
    calc H.edist (Sum.inr 0) (Sum.inr m) ≤ (KS n).edist (Sum.inr 0) (Sum.inr m) :=
          edist_le_of_le (by simp [H]) _ _
      _ = 3 := hG
  have hgt : 2 < H.edist (Sum.inr 0) (Sum.inr m) := by
    rw [two_lt_edist_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [show (0 : Fin n) ≠ m from fun h => hm h.symm]
    · rw [add_adj hxy]
      rintro (h | h)
      · rw [KS_adj_inr_inr] at h
        exact h.2.1 rfl
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact hxR h2.symm
        · exact hyR h2.symm
    · rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      have h1' : (KS n).Adj (Sum.inr 0) w := by
        rw [add_adj hxy] at h1
        rcases h1 with h1 | h1
        · exact h1
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact absurd h3.symm hxR
          · exact absurd h3.symm hyR
      rw [KS_neighbors_center] at h1'
      rw [h1'] at h2
      rw [add_adj hxy] at h2
      rcases h2 with h2 | h2
      · rw [KS_adj_inr_inl] at h2
        exact hm h2
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨-, h3⟩ | ⟨-, h3⟩
        · exact hyL h3.symm
        · exact hxL h3.symm
  refine le_antisymm hle ?_
  rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
  exact Order.add_one_le_of_lt hgt

set_option maxHeartbeats 1000000 in
lemma edist_R0_Rm_sup_L0Rk {k m : Fin n} (hk : k ≠ 0) (hm : m ≠ 0) (hmk : m ≠ k) :
    (KS n ⊔ fromEdgeSet {s(Sum.inl (0 : Fin n), Sum.inr k)}).edist (Sum.inr 0) (Sum.inr m) = 3 := by
  let H := KS n ⊔ fromEdgeSet {s(Sum.inl (0 : Fin n), Sum.inr k)}
  have hxy : (Sum.inl (0 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inr k := by simp
  have hG : (KS n).edist (Sum.inr 0) (Sum.inr m) = 3 := by
    rw [KS_edist_inr_inr]
    rw [if_neg (show ¬ (0 : Fin n) = m from fun h => hm h.symm), if_pos (Or.inl rfl)]
  have hle : H.edist (Sum.inr 0) (Sum.inr m) ≤ 3 := by
    calc H.edist (Sum.inr 0) (Sum.inr m) ≤ (KS n).edist (Sum.inr 0) (Sum.inr m) :=
          edist_le_of_le (by simp [H]) _ _
      _ = 3 := hG
  have hgt : 2 < H.edist (Sum.inr 0) (Sum.inr m) := by
    rw [two_lt_edist_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [show (0 : Fin n) ≠ m from fun h => hm h.symm]
    · rw [add_adj hxy]
      rintro (h | h)
      · rw [KS_adj_inr_inr] at h
        exact h.2.1 rfl
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact Sum.inr_ne_inl h2
        · exact hk (Sum.inr.inj h2).symm
    · rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      have h1' : (KS n).Adj (Sum.inr 0) w := by
        rw [add_adj hxy] at h1
        rcases h1 with h1 | h1
        · exact h1
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact absurd h3 Sum.inr_ne_inl
          · exact absurd (hk (Sum.inr.inj h3).symm) not_false
      rw [KS_neighbors_center] at h1'
      rw [h1'] at h2
      rw [add_adj hxy] at h2
      rcases h2 with h2 | h2
      · rw [KS_adj_inr_inl] at h2
        exact hm h2
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact Sum.inr_ne_inl h3
        · exact hmk (Sum.inr.inj h3)
  refine le_antisymm hle ?_
  rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
  exact Order.add_one_le_of_lt hgt

set_option maxHeartbeats 1000000 in
lemma edist_R0_Rk_sup_L0Rk {k : Fin n} (hk : k ≠ 0) :
    (KS n ⊔ fromEdgeSet {s(Sum.inl (0 : Fin n), Sum.inr k)}).edist (Sum.inr 0) (Sum.inr k) = 2 := by
  let H := KS n ⊔ fromEdgeSet {s(Sum.inl (0 : Fin n), Sum.inr k)}
  have hxy : (Sum.inl (0 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inr k := by simp
  have hne : (Sum.inr 0 : Fin n ⊕ Fin n) ≠ Sum.inr k := by
    simp [show (0 : Fin n) ≠ k from fun h => hk h.symm]
  have hnot : ¬ H.Adj (Sum.inr 0) (Sum.inr k) := by
    rw [add_adj hxy]
    rintro (h | h)
    · rw [KS_adj_inr_inr] at h
      exact h.2.1 rfl
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact Sum.inr_ne_inl h2
      · exact hk (Sum.inr.inj h2).symm
  have hle : H.edist (Sum.inr 0) (Sum.inr k) ≤ 2 := by
    refine edist_le_two (H := H) (y := Sum.inl 0) ?_ ?_
    · rw [add_adj hxy]
      exact Or.inl ((KS_adj_inr_inl).2 rfl)
    · rw [add_adj hxy]
      exact Or.inr rfl
  exact le_antisymm hle (two_le_edist hne hnot)


open SimpleGraph
variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 1000000 in
lemma edist_R0_Rm_sup_LkR0 {k m : Fin n} (_hk : k ≠ 0) (hm : m ≠ 0) (hmk : m ≠ k) :
    (KS n ⊔ fromEdgeSet {s(Sum.inl k, Sum.inr (0 : Fin n))}).edist (Sum.inr 0) (Sum.inr m) = 3 := by
  let H := KS n ⊔ fromEdgeSet {s(Sum.inl k, Sum.inr (0 : Fin n))}
  have hxy : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inr 0 := by simp
  have hG : (KS n).edist (Sum.inr 0) (Sum.inr m) = 3 := by
    rw [KS_edist_inr_inr]
    rw [if_neg (show ¬ (0 : Fin n) = m from fun h => hm h.symm), if_pos (Or.inl rfl)]
  have hle : H.edist (Sum.inr 0) (Sum.inr m) ≤ 3 := by
    calc H.edist (Sum.inr 0) (Sum.inr m) ≤ (KS n).edist (Sum.inr 0) (Sum.inr m) :=
          edist_le_of_le (by simp [H]) _ _
      _ = 3 := hG
  have hgt : 2 < H.edist (Sum.inr 0) (Sum.inr m) := by
    rw [two_lt_edist_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [show (0 : Fin n) ≠ m from fun h => hm h.symm]
    · rw [add_adj hxy]
      rintro (h | h)
      · rw [KS_adj_inr_inr] at h
        exact h.2.1 rfl
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact Sum.inr_ne_inl h2
        · exact Sum.inr_ne_inl h2
    · rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      have hw' : w = Sum.inl 0 ∨ w = Sum.inl k := by
        rw [add_adj hxy] at h1
        rcases h1 with h1 | h1
        · exact Or.inl ((KS_neighbors_center).1 h1)
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨h3, -⟩ | ⟨-, h3⟩
          · exact absurd h3 Sum.inr_ne_inl
          · exact Or.inr h3
      rcases hw' with hw' | hw'
      · rw [hw'] at h2
        rw [add_adj hxy] at h2
        rcases h2 with h2 | h2
        · rw [KS_adj_inr_inl] at h2
          exact hm h2
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact Sum.inr_ne_inl h3
          · exact hm (Sum.inr.inj h3)
      · rw [hw'] at h2
        rw [add_adj hxy] at h2
        rcases h2 with h2 | h2
        · rw [KS_adj_inr_inl] at h2
          exact hmk h2
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact Sum.inr_ne_inl h3
          · exact hm (Sum.inr.inj h3)
  refine le_antisymm hle ?_
  rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
  exact Order.add_one_le_of_lt hgt

set_option maxHeartbeats 1000000 in
lemma edist_R0_Rk_sup_LkR0 {k : Fin n} (hk : k ≠ 0) :
    (KS n ⊔ fromEdgeSet {s(Sum.inl k, Sum.inr (0 : Fin n))}).edist (Sum.inr 0) (Sum.inr k) = 2 := by
  let H := KS n ⊔ fromEdgeSet {s(Sum.inl k, Sum.inr (0 : Fin n))}
  have hxy : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inr 0 := by simp
  have hne : (Sum.inr 0 : Fin n ⊕ Fin n) ≠ Sum.inr k := by
    simp [show (0 : Fin n) ≠ k from fun h => hk h.symm]
  have hnot : ¬ H.Adj (Sum.inr 0) (Sum.inr k) := by
    rw [add_adj hxy]
    rintro (h | h)
    · rw [KS_adj_inr_inr] at h
      exact h.2.1 rfl
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact Sum.inr_ne_inl h2
      · exact Sum.inr_ne_inl h2
  have hle : H.edist (Sum.inr 0) (Sum.inr k) ≤ 2 := by
    refine edist_le_two (H := H) (y := Sum.inl k) ?_ ?_
    · rw [add_adj hxy]
      exact Or.inr Sym2.eq_swap
    · rw [add_adj hxy]
      exact Or.inl ((KS_adj_inl_inr).2 rfl)
  exact le_antisymm hle (two_le_edist hne hnot)


open SimpleGraph

lemma sum_delta_sym2 {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y) (c : ℚ) :
    ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if s(u, v) = s(x, y) then c else 0 : ℚ) = c + c := by
  have hpt : ∀ u v : α, (if s(u, v) = s(x, y) then c else 0 : ℚ) =
      (if u = x ∧ v = y then c else 0) + (if u = y ∧ v = x then c else 0) := by
    intro u v
    by_cases h1 : u = x ∧ v = y
    · have hs : s(u, v) = s(x, y) := by rw [h1.1, h1.2]
      have h2 : ¬ (u = y ∧ v = x) := by
        rintro ⟨huy, -⟩
        exact hxy (h1.1.symm.trans huy)
      rw [if_pos hs, if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : u = y ∧ v = x
      · have hs : s(u, v) = s(x, y) := by rw [h2.1, h2.2, Sym2.eq_swap]
        rw [if_pos hs, if_neg h1, if_pos h2, zero_add]
      · have h3 : s(u, v) ≠ s(x, y) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with h | h
          · exact h1 ⟨h.1, h.2⟩
          · exact h2 ⟨h.1, h.2⟩
        rw [if_neg h3, if_neg h1, if_neg h2, add_zero]
  calc ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if s(u, v) = s(x, y) then c else 0 : ℚ)
      = ∑ u : α, ∑ v ∈ Finset.univ.erase u,
          ((if u = x ∧ v = y then c else 0) + (if u = y ∧ v = x then c else 0)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpt u v
    _ = c + c := by
        simp only [Finset.sum_add_distrib]
        rw [sum_delta_pair x y hxy c, sum_delta_pair y x (Ne.symm hxy) c]


open SimpleGraph
variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 2000000 in
lemma closeness_add_far {x y : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (h2 : (KS n).edist x y = 2)
    (hxL : x ≠ Sum.inl 0) (hxR : x ≠ Sum.inr 0)
    (hyL : y ≠ Sum.inl 0) (hyR : y ≠ Sum.inr 0) :
    closeness ((KS n) ⊔ fromEdgeSet {s(x, y)}) = closeness (KS n) + 1/2 := by
  let H := KS n ⊔ fromEdgeSet {s(x, y)}
  have hpoint : ∀ u v : Fin n ⊕ Fin n, weight (H.edist u v) =
      weight ((KS n).edist u v) + (if s(u, v) = s(x, y) then (1/4 : ℚ) else 0) := by
    intro u v
    by_cases hp : s(u, v) = s(x, y)
    · have hpair := hp
      rw [Sym2.eq_iff] at hpair
      have hH1 : H.edist u v = 1 := by
        rw [edist_eq_one_iff_adj, add_adj hxy]
        exact Or.inr hp
      have hG2 : (KS n).edist u v = 2 := by
        rcases hpair with h | h
        · rw [h.1, h.2]; exact h2
        · rw [h.1, h.2, SimpleGraph.edist_comm]; exact h2
      rw [hH1, hG2, if_pos hp, weight_one, weight_two]
      ring
    · by_cases h3 : (KS n).edist u v = 3
      · obtain ⟨m, hm, hshape⟩ := KS_edist_eq_three_iff.1 h3
        have hH3 : H.edist u v = 3 := by
          rcases hshape with h | h
          · rw [h.1, h.2]
            exact edist_R0_Rm_sup_far hxy hxL hxR hyL hyR hm
          · rw [h.1, h.2, SimpleGraph.edist_comm]
            exact edist_R0_Rm_sup_far hxy hxL hxR hyL hyR hm
        rw [hH3, h3, if_neg hp, weight_three]
        ring
      · have hle2 : (KS n).edist u v ≤ 2 :=
          le_two_of_le_three_ne_three (KS_edist_le_three u v) h3
        have heq := edist_sup_fromEdgeSet_of_le_two (G := KS n) (x := x) (y := y) hp hle2
        rw [heq, if_neg hp]
        ring
  calc closeness H
      = ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((KS n).edist u v) + (if s(u, v) = s(x, y) then (1/4 : ℚ) else 0)) := by
        simp only [closeness]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpoint u v
    _ = closeness (KS n) + 1/2 := by
        simp only [closeness, Finset.sum_add_distrib]
        rw [sum_delta_sym2 x y hxy (1/4)]
        norm_num


open SimpleGraph
variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 2000000 in
lemma closeness_add_L0Rk {k : Fin n} (hk : k ≠ 0) :
    closeness ((KS n) ⊔ fromEdgeSet {s(Sum.inl (0 : Fin n), Sum.inr k)}) =
      closeness (KS n) + 3/4 := by
  let H := KS n ⊔ fromEdgeSet {s(Sum.inl (0 : Fin n), Sum.inr k)}
  have hxy : (Sum.inl (0 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inr k := by simp
  have h2e : (KS n).edist (Sum.inl (0 : Fin n)) (Sum.inr k) = 2 := by
    rw [KS_edist_inl_inr]
    rw [if_neg (show ¬ (0 : Fin n) = k from fun h => hk h.symm)]
  have hpoint : ∀ u v : Fin n ⊕ Fin n, weight (H.edist u v) =
      weight ((KS n).edist u v) + (if s(u, v) = s(Sum.inl (0 : Fin n), Sum.inr k) then (1/4 : ℚ) else 0)
        + (if s(u, v) = s(Sum.inr 0, Sum.inr k) then (1/8 : ℚ) else 0) := by
    intro u v
    by_cases hp : s(u, v) = s(Sum.inl (0 : Fin n), Sum.inr k)
    · have hpair := hp
      rw [Sym2.eq_iff] at hpair
      have hH1 : H.edist u v = 1 := by
        rw [edist_eq_one_iff_adj, add_adj hxy]
        exact Or.inr hp
      have hG2 : (KS n).edist u v = 2 := by
        rcases hpair with h | h
        · rw [h.1, h.2]; exact h2e
        · rw [h.1, h.2, SimpleGraph.edist_comm]; exact h2e
      have hq0 : ¬ s(u, v) = s(Sum.inr 0, Sum.inr k) := by
        intro h
        rw [hp] at h
        rw [Sym2.eq_iff] at h
        rcases h with h | h
        · exact Sum.inl_ne_inr h.1
        · exact Sum.inl_ne_inr h.1
      rw [hH1, hG2, if_pos hp, if_neg hq0, weight_one, weight_two]
      ring
    · by_cases hq : s(u, v) = s(Sum.inr 0, Sum.inr k)
      · have hpair := hq
        rw [Sym2.eq_iff] at hpair
        have hG3 : (KS n).edist u v = 3 := by
          rcases hpair with h | h
          · rw [h.1, h.2, KS_edist_inr_inr]
            rw [if_neg (show ¬ (0 : Fin n) = k from fun hh => hk hh.symm), if_pos (Or.inl rfl)]
          · rw [h.1, h.2, SimpleGraph.edist_comm, KS_edist_inr_inr]
            rw [if_neg (show ¬ (0 : Fin n) = k from fun hh => hk hh.symm), if_pos (Or.inl rfl)]
        have hH2 : H.edist u v = 2 := by
          rcases hpair with h | h
          · rw [h.1, h.2]
            exact edist_R0_Rk_sup_L0Rk hk
          · rw [h.1, h.2, SimpleGraph.edist_comm]
            exact edist_R0_Rk_sup_L0Rk hk
        rw [hH2, hG3, if_neg hp, if_pos hq, weight_two, weight_three]
        ring
      · by_cases h3 : (KS n).edist u v = 3
        · obtain ⟨m, hm, hshape⟩ := KS_edist_eq_three_iff.1 h3
          have hmk : m ≠ k := by
            intro hmk
            apply hq
            rcases hshape with h | h
            · rw [h.1, h.2, hmk]
            · rw [h.1, h.2, hmk, Sym2.eq_swap]
          have hH3 : H.edist u v = 3 := by
            rcases hshape with h | h
            · rw [h.1, h.2]
              exact edist_R0_Rm_sup_L0Rk hk hm hmk
            · rw [h.1, h.2, SimpleGraph.edist_comm]
              exact edist_R0_Rm_sup_L0Rk hk hm hmk
          rw [hH3, h3, if_neg hp, if_neg hq, weight_three]
          ring
        · have hle2 : (KS n).edist u v ≤ 2 :=
            le_two_of_le_three_ne_three (KS_edist_le_three u v) h3
          have heq := edist_sup_fromEdgeSet_of_le_two (G := KS n) (x := Sum.inl (0 : Fin n)) (y := Sum.inr k) hp hle2
          rw [heq, if_neg hp, if_neg hq]
          ring
  calc closeness H
      = ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((KS n).edist u v) + (if s(u, v) = s(Sum.inl (0 : Fin n), Sum.inr k) then (1/4 : ℚ) else 0)
            + (if s(u, v) = s(Sum.inr 0, Sum.inr k) then (1/8 : ℚ) else 0)) := by
        simp only [closeness]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpoint u v
    _ = closeness (KS n) + (1/4 + 1/4) + (1/8 + 1/8) := by
        simp only [closeness, Finset.sum_add_distrib]
        rw [sum_delta_sym2 (Sum.inl (0 : Fin n)) (Sum.inr k) hxy (1/4),
            sum_delta_sym2 (Sum.inr (0 : Fin n)) (Sum.inr k)
              (by simp [show (0 : Fin n) ≠ k from fun h => hk h.symm]) (1/8)]
    _ = closeness (KS n) + 3/4 := by ring


open SimpleGraph
variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 2000000 in
lemma closeness_add_LkR0 {k : Fin n} (hk : k ≠ 0) :
    closeness ((KS n) ⊔ fromEdgeSet {s(Sum.inl k, Sum.inr (0 : Fin n))}) =
      closeness (KS n) + 3/4 := by
  let H := KS n ⊔ fromEdgeSet {s(Sum.inl k, Sum.inr (0 : Fin n))}
  have hxy : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inr 0 := by simp
  have h2e : (KS n).edist (Sum.inl k) (Sum.inr (0 : Fin n)) = 2 := by
    rw [KS_edist_inl_inr]
    rw [if_neg hk]
  have hpoint : ∀ u v : Fin n ⊕ Fin n, weight (H.edist u v) =
      weight ((KS n).edist u v) + (if s(u, v) = s(Sum.inl k, Sum.inr (0 : Fin n)) then (1/4 : ℚ) else 0)
        + (if s(u, v) = s(Sum.inr 0, Sum.inr k) then (1/8 : ℚ) else 0) := by
    intro u v
    by_cases hp : s(u, v) = s(Sum.inl k, Sum.inr (0 : Fin n))
    · have hpair := hp
      rw [Sym2.eq_iff] at hpair
      have hH1 : H.edist u v = 1 := by
        rw [edist_eq_one_iff_adj, add_adj hxy]
        exact Or.inr hp
      have hG2 : (KS n).edist u v = 2 := by
        rcases hpair with h | h
        · rw [h.1, h.2]; exact h2e
        · rw [h.1, h.2, SimpleGraph.edist_comm]; exact h2e
      have hq0 : ¬ s(u, v) = s(Sum.inr 0, Sum.inr k) := by
        intro h
        rw [hp] at h
        rw [Sym2.eq_iff] at h
        rcases h with h | h
        · exact Sum.inl_ne_inr h.1
        · exact Sum.inl_ne_inr h.1
      rw [hH1, hG2, if_pos hp, if_neg hq0, weight_one, weight_two]
      ring
    · by_cases hq : s(u, v) = s(Sum.inr 0, Sum.inr k)
      · have hpair := hq
        rw [Sym2.eq_iff] at hpair
        have hG3 : (KS n).edist u v = 3 := by
          rcases hpair with h | h
          · rw [h.1, h.2, KS_edist_inr_inr]
            rw [if_neg (show ¬ (0 : Fin n) = k from fun hh => hk hh.symm), if_pos (Or.inl rfl)]
          · rw [h.1, h.2, SimpleGraph.edist_comm, KS_edist_inr_inr]
            rw [if_neg (show ¬ (0 : Fin n) = k from fun hh => hk hh.symm), if_pos (Or.inl rfl)]
        have hH2 : H.edist u v = 2 := by
          rcases hpair with h | h
          · rw [h.1, h.2]
            exact edist_R0_Rk_sup_LkR0 hk
          · rw [h.1, h.2, SimpleGraph.edist_comm]
            exact edist_R0_Rk_sup_LkR0 hk
        rw [hH2, hG3, if_neg hp, if_pos hq, weight_two, weight_three]
        ring
      · by_cases h3 : (KS n).edist u v = 3
        · obtain ⟨m, hm, hshape⟩ := KS_edist_eq_three_iff.1 h3
          have hmk : m ≠ k := by
            intro hmk
            apply hq
            rcases hshape with h | h
            · rw [h.1, h.2, hmk]
            · rw [h.1, h.2, hmk, Sym2.eq_swap]
          have hH3 : H.edist u v = 3 := by
            rcases hshape with h | h
            · rw [h.1, h.2]
              exact edist_R0_Rm_sup_LkR0 hk hm hmk
            · rw [h.1, h.2, SimpleGraph.edist_comm]
              exact edist_R0_Rm_sup_LkR0 hk hm hmk
          rw [hH3, h3, if_neg hp, if_neg hq, weight_three]
          ring
        · have hle2 : (KS n).edist u v ≤ 2 :=
            le_two_of_le_three_ne_three (KS_edist_le_three u v) h3
          have heq := edist_sup_fromEdgeSet_of_le_two (G := KS n) (x := Sum.inl k) (y := Sum.inr (0 : Fin n)) hp hle2
          rw [heq, if_neg hp, if_neg hq]
          ring
  calc closeness H
      = ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((KS n).edist u v) + (if s(u, v) = s(Sum.inl k, Sum.inr (0 : Fin n)) then (1/4 : ℚ) else 0)
            + (if s(u, v) = s(Sum.inr 0, Sum.inr k) then (1/8 : ℚ) else 0)) := by
        simp only [closeness]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpoint u v
    _ = closeness (KS n) + (1/4 + 1/4) + (1/8 + 1/8) := by
        simp only [closeness, Finset.sum_add_distrib]
        rw [sum_delta_sym2 (Sum.inl k) (Sum.inr (0 : Fin n)) hxy (1/4),
            sum_delta_sym2 (Sum.inr (0 : Fin n)) (Sum.inr k)
              (by simp [show (0 : Fin n) ≠ k from fun h => hk h.symm]) (1/8)]
    _ = closeness (KS n) + 3/4 := by ring


open SimpleGraph
variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 4000000 in
lemma thm8_proof (hn : 3 ≤ n) :
    additional (KS n) = (((5 * (n : ℚ) ^ 2 - n + 2) / 4 : ℚ) : WithBot ℚ) := by
  have hC : closeness (KS n) = (5 * (n : ℚ) ^ 2 - 2 * n + 1) / 4 := thm6 n
  have hnq : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hkey : ∀ e ∈ (KS n)ᶜ.edgeFinset,
      ((closeness (KS n ⊔ fromEdgeSet {e}) : ℚ) : WithBot ℚ) ≤
        (((5 * (n : ℚ) ^ 2 - n + 2) / 4 : ℚ) : WithBot ℚ) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, compl_adj] at he
      obtain ⟨huv, hnon⟩ := he
      rw [WithBot.coe_le_coe]
      rcases u with i | i <;> rcases v with j | j
      · -- L_i L_j
        have hij : i ≠ j := fun h => huv (by rw [h])
        have hi0 : i ≠ 0 := fun h => hnon ((KS_adj_inl_inl).2 ⟨hij, Or.inl h⟩)
        have hj0 : j ≠ 0 := fun h => hnon ((KS_adj_inl_inl).2 ⟨hij, Or.inr h⟩)
        have h2 : (KS n).edist (Sum.inl i) (Sum.inl j) = 2 := by
          rw [KS_edist_inl_inl, if_neg hij,
            if_neg (show ¬ (i = 0 ∨ j = 0) from fun h => h.elim hi0 hj0)]
        have hbound := closeness_add_far (x := Sum.inl i) (y := Sum.inl j)
          (by simpa using hij) h2 (by simpa using hi0) (by simp) (by simpa using hj0) (by simp)
        calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inl i, Sum.inl j)})
            = closeness (KS n) + 1/2 := hbound
          _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; nlinarith
      · -- L_i R_j
        have hij : i ≠ j := by
          rw [KS_adj_inl_inr] at hnon
          exact hnon
        by_cases hi : i = 0
        · subst hi
          have hj0 : j ≠ 0 := fun h => hij h.symm
          calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inl (0 : Fin n), Sum.inr j)})
              = closeness (KS n) + 3/4 := closeness_add_L0Rk (k := j) hj0
            _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; nlinarith
        · by_cases hj : j = 0
          · subst hj
            calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inl i, Sum.inr (0 : Fin n))})
                = closeness (KS n) + 3/4 := closeness_add_LkR0 (k := i) hi
              _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; nlinarith
          · have h2 : (KS n).edist (Sum.inl i) (Sum.inr j) = 2 := by
              rw [KS_edist_inl_inr, if_neg hij]
            have hbound := closeness_add_far (x := Sum.inl i) (y := Sum.inr j)
              (by simpa using hij) h2 (by simpa using hi) (by simp) (by simp) (by simpa using hj)
            calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inl i, Sum.inr j)})
                = closeness (KS n) + 1/2 := hbound
              _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; nlinarith
      · -- R_i L_j
        have hij : i ≠ j := by
          rw [KS_adj_inr_inl] at hnon
          exact hnon
        by_cases hj : j = 0
        · subst hj
          have hi0 : i ≠ 0 := fun h => hij h
          calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inr i, Sum.inl (0 : Fin n))})
              = closeness (KS n ⊔ fromEdgeSet {s(Sum.inl (0 : Fin n), Sum.inr i)}) := by
                rw [Sym2.eq_swap]
            _ = closeness (KS n) + 3/4 := closeness_add_L0Rk (k := i) hi0
            _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; nlinarith
        · by_cases hi : i = 0
          · subst hi
            calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inr (0 : Fin n), Sum.inl j)})
                = closeness (KS n ⊔ fromEdgeSet {s(Sum.inl j, Sum.inr (0 : Fin n))}) := by
                  rw [Sym2.eq_swap]
              _ = closeness (KS n) + 3/4 := closeness_add_LkR0 (k := j) hj
              _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; nlinarith
          · have h2 : (KS n).edist (Sum.inl j) (Sum.inr i) = 2 := by
              rw [KS_edist_inl_inr, if_neg (fun h => hij h.symm)]
            have hbound := closeness_add_far (x := Sum.inl j) (y := Sum.inr i)
              (by simpa using hij) h2 (by simpa using hj) (by simp) (by simp) (by simpa using hi)
            calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inr i, Sum.inl j)})
                = closeness (KS n ⊔ fromEdgeSet {s(Sum.inl j, Sum.inr i)}) := by
                  rw [Sym2.eq_swap]
              _ = closeness (KS n) + 1/2 := hbound
              _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; nlinarith
      · -- R_i R_j
        have hij : i ≠ j := fun h => huv (by rw [h])
        by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := fun h => hij h.symm
          calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inr (0 : Fin n), Sum.inr j)})
              = closeness (KS n) + ((n : ℚ) + 1) / 4 := by
                simpa [KS] using star_prism_add_R0Rk n j hj
            _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; ring_nf; nlinarith
        · by_cases hj : j = 0
          · subst hj
            calc closeness (KS n ⊔ fromEdgeSet {s(Sum.inr i, Sum.inr (0 : Fin n))})
                = closeness (KS n ⊔ fromEdgeSet {s(Sum.inr (0 : Fin n), Sum.inr i)}) := by
                  rw [Sym2.eq_swap]
              _ = closeness (KS n) + ((n : ℚ) + 1) / 4 := by
                  simpa [KS] using star_prism_add_R0Rk n i hi
              _ ≤ (5 * (n : ℚ) ^ 2 - n + 2) / 4 := by rw [hC]; ring_nf; nlinarith
          · exact absurd ((KS_adj_inr_inr).2 ⟨hij, hi, hj⟩) hnon
  rw [additional]
  apply le_antisymm
  · exact Finset.sup_le hkey
  · let k1 : Fin n := ⟨1, by omega⟩
    have hk1 : k1 ≠ 0 := by simp [k1]
    have hmem : s(Sum.inr (0 : Fin n), Sum.inr k1) ∈ (KS n)ᶜ.edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet, compl_adj]
      refine ⟨by simp [show (0 : Fin n) ≠ k1 from fun h => hk1 h.symm], ?_⟩
      rw [KS_adj_inr_inr]
      exact fun h => h.2.1 rfl
    have hle := Finset.le_sup (s := (KS n)ᶜ.edgeFinset)
      (f := fun e => ((closeness (KS n ⊔ fromEdgeSet {e}) : ℚ) : WithBot ℚ)) hmem
    have hval : closeness (KS n ⊔ fromEdgeSet {s(Sum.inr (0 : Fin n), Sum.inr k1)}) =
        closeness (KS n) + ((n : ℚ) + 1) / 4 := by
      simpa [KS] using star_prism_add_R0Rk n k1 hk1
    have heq : ((closeness (KS n ⊔ fromEdgeSet {s(Sum.inr (0 : Fin n), Sum.inr k1)}) : ℚ) : WithBot ℚ) =
        (((5 * (n : ℚ) ^ 2 - n + 2) / 4 : ℚ) : WithBot ℚ) := by
      rw [hval, hC]
      congr 1
      ring
    rw [← heq]
    exact hle


end Thm8Aux
end Dangalchev2026

open Dangalchev2026 SimpleGraph in
/-- Theorem 8 of Dangalchev (2026): the additional closeness of the star prism
`S_n \bar S_n` is `(5n² - n + 2)/4`. -/
theorem solution (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    additional (compPrism (star n)) = (((5 * (n : ℚ) ^ 2 - n + 2) / 4 : ℚ) : WithBot ℚ) :=
  Dangalchev2026.Thm8Aux.thm8_proof hn
