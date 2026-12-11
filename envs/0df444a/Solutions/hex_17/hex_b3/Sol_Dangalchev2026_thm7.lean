-- Prove2me | solution 1 for Dangalchev2026.thm7
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T14:30:14.315516+00:00
-- url     : https://prove2.me/submissions/be2e47a8-f222-4d8d-88cf-263a46df22a1

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_42.hex_37.Thm_Dangalchev2026_thm6
import Mathlib

/-!
# Residual closeness of the star complementary prism

We prove `residual (compPrism (star n)) = (5n² - 5n)/4` for `n ≥ 3`.

The graph `G = compPrism (star n)` has vertex set `Fin n ⊕ Fin n` (left copy `L i = inl i`,
right copy `R i = inr i`).  Its distance table is
* `L i — L j`: `0`, `1` (one is `0`), `2`;
* `L i — R j`: `1` (if `i = j`), `2`;
* `R i — R j`: `0`, `1` (both nonzero, distinct), `3` (one is `0`).

The centre matching edge `L 0 — R 0` is a pendant edge of `R 0`, so deleting it isolates `R 0`
and drops the closeness by `2 * row(R 0) = (3n+1)/4`.  Every other edge drops the closeness by at
most `(3n+1)/4`; we prove this by an explicit pointwise comparison, exhibiting detour walks of
length at most one more than the original distance (and of length `4` for the two endpoints of the
deleted edge).
-/


namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ} [NeZero n]

/-- The star complementary prism `S_n \bar S_n`. -/
abbrev KS (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) := compPrism (star n)

lemma weight_zero : weight (0 : ℕ∞) = 1 := by norm_num [weight]
lemma weight_one : weight 1 = (1/2 : ℚ) := by norm_num [weight]
lemma weight_two : weight 2 = (1/4 : ℚ) := by norm_num [weight]
lemma weight_three : weight 3 = (1/8 : ℚ) := by norm_num [weight]
lemma weight_four : weight 4 = (1/16 : ℚ) := by norm_num [weight]
lemma weight_five : weight 5 = (1/32 : ℚ) := by norm_num [weight]
lemma weight_top : weight (⊤ : ℕ∞) = 0 := by simp [weight]

/-- The weight is nonnegative. -/
lemma weight_nonneg (d : ℕ∞) : 0 ≤ weight d := by
  simp only [weight]; split_ifs <;> positivity

/-- The weight is antitone in the extended distance. -/
lemma weight_anti {d₁ d₂ : ℕ∞} (h : d₁ ≤ d₂) : weight d₂ ≤ weight d₁ := by
  by_cases h₂ : d₂ = ⊤
  · rw [h₂, weight_top]; exact weight_nonneg _
  · have h₁ : d₁ ≠ ⊤ := fun hh => h₂ (top_le_iff.1 (hh ▸ h))
    have hab : d₁.toNat ≤ d₂.toNat := ENat.toNat_le_toNat h h₂
    simp only [weight, if_neg h₂, if_neg h₁]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

lemma edist_le_of_le {V : Type*} {G H : SimpleGraph V} (h : H ≤ G) (u v : V) :
    G.edist u v ≤ H.edist u v := by
  by_cases hr : H.edist u v = ⊤
  · simp [hr]
  · obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top hr
    rw [← hp]
    simpa using edist_le (p.map (SimpleGraph.Hom.ofLE h))

/-- Deleting edges only increases distances. -/
lemma edist_deleteEdges_ge {V : Type*} {G : SimpleGraph V} (s : Set (Sym2 V)) (u v : V) :
    G.edist u v ≤ (G.deleteEdges s).edist u v :=
  edist_le_of_le (SimpleGraph.deleteEdges_le s) u v

lemma edist_le_two {W : Type*} {H : SimpleGraph W} {x y z : W} (h1 : H.Adj x y) (h2 : H.Adj y z) :
    H.edist x z ≤ 2 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans (by simp)

lemma edist_le_three {W : Type*} {H : SimpleGraph W} {x y z w : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) : H.edist x w ≤ 3 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))).trans (by simp)

lemma edist_le_four {W : Type*} {H : SimpleGraph W} {x y z w t : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) (h4 : H.Adj w t) : H.edist x t ≤ 4 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil))))).trans (by simp)

lemma edist_le_five {W : Type*} {H : SimpleGraph W} {x y z w t s : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) (h4 : H.Adj w t) (h5 : H.Adj t s) :
    H.edist x s ≤ 5 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 .nil)))))).trans
    (by simp)

/-- If a walk of length `m` exists in `H` and `G` has distance `m`, then `H` has distance `m`
(where `H ≤ G`). -/
lemma edist_eq_of_le_walk {V : Type*} {G H : SimpleGraph V} (hHG : H ≤ G) {u v : V} {m : ℕ}
    (hle : H.edist u v ≤ m) (hm : G.edist u v = m) : H.edist u v = m :=
  le_antisymm hle (hm ▸ edist_le_of_le hHG u v)

lemma two_le_edist {W : Type*} {H : SimpleGraph W} {x y : W} (hne : x ≠ y) (hadj : ¬ H.Adj x y) :
    2 ≤ H.edist x y := by
  by_contra h
  rw [not_le] at h
  lift H.edist x y to ℕ using h.ne_top with k hk
  have : k < 2 := by exact_mod_cast h
  interval_cases k
  · exact hne (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact hadj (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm)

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

lemma KS_edist_inr_inl' (i j : Fin n) :
    (KS n).edist (Sum.inr i) (Sum.inl j) = if i = j then 1 else 2 := by
  rw [SimpleGraph.edist_comm, KS_edist_inl_inr]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hh => h hh.symm)]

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

lemma sum_delta_family {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (x y : ι → α) (hxy : ∀ j, x j ≠ y j) (c : ℚ) :
    ∑ u : α, ∑ v ∈ Finset.univ.erase u, ∑ j : ι,
        (if u = x j ∧ v = y j then c else 0 : ℚ) = Fintype.card ι * c := by
  calc ∑ u : α, ∑ v ∈ Finset.univ.erase u, ∑ j : ι,
        (if u = x j ∧ v = y j then c else 0 : ℚ)
      = ∑ u : α, ∑ j : ι, ∑ v ∈ Finset.univ.erase u,
          (if u = x j ∧ v = y j then c else 0 : ℚ) := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
    _ = ∑ j : ι, ∑ u : α, ∑ v ∈ Finset.univ.erase u,
          (if u = x j ∧ v = y j then c else 0 : ℚ) := Finset.sum_comm
    _ = ∑ j : ι, c := by
        apply Finset.sum_congr rfl
        intro j _
        exact sum_delta_pair (x j) (y j) (hxy j) c
    _ = Fintype.card ι * c := by simp

/-- The charge for deleting a leaf matching edge `L a — R a` (`a ≠ 0`). -/
def δleaf (a : Fin n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℚ
  | Sum.inl i, Sum.inl _ => 0
  | Sum.inl i, Sum.inr j =>
      if i = a then (if j = a then 7/16 else if j = 0 then 0 else 1/8)
      else if i = 0 ∧ j = a then 1/8 else 0
  | Sum.inr i, Sum.inl j =>
      if i = a then (if j = a then 7/16 else if j = 0 then 1/8 else 0)
      else if i = 0 then 0 else if j = a then 1/8 else 0
  | Sum.inr i, Sum.inr j =>
      if i = 0 ∧ j = a then 1/16
      else if i = a ∧ j = 0 then 1/16 else 0

/-- The charge for deleting the left star edge `L 0 — L a` (`a ≠ 0`).

The two endpoint pairs and a few short pairs are charged their full `G`-weight, which makes the
corresponding pointwise inequality trivial (`weight ≥ 0`). -/
def δleft (a : Fin n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℚ
  | Sum.inl i, Sum.inl j =>
      (if i = 0 ∧ j = a then 9/16 else 0)
      + (if i = a ∧ j = 0 then 9/16 else 0)
      + (if i = a ∧ j ≠ 0 ∧ j ≠ a then 1/8 else 0)
      + (if j = a ∧ i ≠ 0 ∧ i ≠ a then 1/8 else 0)
  | Sum.inl i, Sum.inr j =>
      (if i = 0 ∧ j = a then 1/8 else 0)
      + (if i = a ∧ j = 0 then 1/4 else 0)
  | Sum.inr i, Sum.inl j =>
      (if i = a ∧ j = 0 then 1/8 else 0)
      + (if i = 0 ∧ j = a then 1/4 else 0)
  | Sum.inr i, Sum.inr j =>
      (if i = 0 ∧ j = a then 1/8 else 0)
      + (if i = a ∧ j = 0 then 1/8 else 0)

/-- The charge for deleting the right clique edge `R a — R b` (`a, b ≠ 0`, `a ≠ b`).

All six affected pairs are charged their full `G`-weight `1/4` or `1/2`, so no detour is needed. -/
def δright (a b : Fin n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℚ
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl i, Sum.inr j =>
      (if i = a ∧ j = b then 1/4 else 0) + (if i = b ∧ j = a then 1/4 else 0)
  | Sum.inr i, Sum.inl j =>
      (if i = a ∧ j = b then 1/4 else 0) + (if i = b ∧ j = a then 1/4 else 0)
  | Sum.inr i, Sum.inr j =>
      (if i = a ∧ j = b then 1/2 else 0) + (if i = b ∧ j = a then 1/2 else 0)



/-- `KS n` with the leaf matching edge `L a — R a` deleted. -/
abbrev Hleaf (a : Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  (KS n).deleteEdges {s(Sum.inl a, Sum.inr a)}

/-- `KS n` with the left star edge `L 0 — L a` deleted. -/
abbrev Hleft (a : Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  (KS n).deleteEdges {s(Sum.inl 0, Sum.inl a)}

/-- `KS n` with the right clique edge `R a — R b` deleted. -/
abbrev Hright (a b : Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  (KS n).deleteEdges {s(Sum.inr a, Sum.inr b)}

lemma Hleaf_le (a : Fin n) : Hleaf a ≤ KS n := SimpleGraph.deleteEdges_le _
lemma Hleft_le (a : Fin n) : Hleft a ≤ KS n := SimpleGraph.deleteEdges_le _
lemma Hright_le (a b : Fin n) : Hright a b ≤ KS n := SimpleGraph.deleteEdges_le _

lemma Hleaf_adj {a : Fin n} (x y : Fin n ⊕ Fin n) :
    (Hleaf a).Adj x y ↔ (KS n).Adj x y ∧ s(x, y) ≠ s(Sum.inl a, Sum.inr a) := by
  rw [Hleaf, SimpleGraph.deleteEdges_adj]; simp

lemma Hleft_adj {a : Fin n} (x y : Fin n ⊕ Fin n) :
    (Hleft a).Adj x y ↔ (KS n).Adj x y ∧ s(x, y) ≠ s(Sum.inl 0, Sum.inl a) := by
  rw [Hleft, SimpleGraph.deleteEdges_adj]; simp

lemma Hright_adj {a b : Fin n} (x y : Fin n ⊕ Fin n) :
    (Hright a b).Adj x y ↔ (KS n).Adj x y ∧ s(x, y) ≠ s(Sum.inr a, Sum.inr b) := by
  rw [Hright, SimpleGraph.deleteEdges_adj]; simp

lemma Hleaf_adj_inl_inl {a i j : Fin n} :
    (Hleaf a).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  rw [Hleaf_adj, KS_adj_inl_inl]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hleaf_adj_inl_inr {a i j : Fin n} :
    (Hleaf a).Adj (Sum.inl i) (Sum.inr j) ↔ i = j ∧ i ≠ a := by
  rw [Hleaf_adj, KS_adj_inl_inr]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    rintro rfl
    exact hne (by simp [h])
  · rintro ⟨rfl, hia⟩
    exact ⟨rfl, by simp [hia]⟩

lemma Hleaf_adj_inr_inl {a i j : Fin n} :
    (Hleaf a).Adj (Sum.inr i) (Sum.inl j) ↔ i = j ∧ i ≠ a := by
  rw [Hleaf_adj, KS_adj_inr_inl]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    rintro rfl
    exact hne (by simp [h])
  · rintro ⟨rfl, hia⟩
    exact ⟨rfl, by simp [hia]⟩

lemma Hleaf_adj_inr_inr {a i j : Fin n} :
    (Hleaf a).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 := by
  rw [Hleaf_adj, KS_adj_inr_inr]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hleft_adj_inl_inl {a i j : Fin n} :
    (Hleft a).Adj (Sum.inl i) (Sum.inl j) ↔
      i ≠ j ∧ (i = 0 ∨ j = 0) ∧ ¬ (i = 0 ∧ j = a) ∧ ¬ (i = a ∧ j = 0) := by
  rw [Hleft_adj, KS_adj_inl_inl]
  constructor
  · rintro ⟨⟨hij, h0⟩, hne⟩
    refine ⟨hij, h0, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      exact hne (by simp)
    · rintro ⟨rfl, rfl⟩
      exact hne (by simp [Sym2.eq_swap])
  · rintro ⟨hij, h0, h1, h2⟩
    refine ⟨⟨hij, h0⟩, ?_⟩
    rintro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact h1 ⟨Sum.inl.inj e1, Sum.inl.inj e2⟩
    · exact h2 ⟨Sum.inl.inj e1, Sum.inl.inj e2⟩

lemma Hleft_adj_inl_inr {a i j : Fin n} :
    (Hleft a).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  rw [Hleft_adj, KS_adj_inl_inr]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hleft_adj_inr_inl {a i j : Fin n} :
    (Hleft a).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by
  rw [Hleft_adj, KS_adj_inr_inl]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hleft_adj_inr_inr {a i j : Fin n} :
    (Hleft a).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 := by
  rw [Hleft_adj, KS_adj_inr_inr]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hright_adj_inl_inl {a b i j : Fin n} :
    (Hright a b).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  rw [Hright_adj, KS_adj_inl_inl]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hright_adj_inl_inr {a b i j : Fin n} :
    (Hright a b).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  rw [Hright_adj, KS_adj_inl_inr]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hright_adj_inr_inl {a b i j : Fin n} :
    (Hright a b).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by
  rw [Hright_adj, KS_adj_inr_inl]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hright_adj_inr_inr {a b i j : Fin n} (hab : a ≠ b) :
    (Hright a b).Adj (Sum.inr i) (Sum.inr j) ↔
      i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 ∧ ¬ (i = a ∧ j = b) ∧ ¬ (i = b ∧ j = a) := by
  rw [Hright_adj, KS_adj_inr_inr]
  constructor
  · rintro ⟨⟨hij, hi, hj⟩, hne⟩
    refine ⟨hij, hi, hj, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      exact hne (by simp [hab])
    · rintro ⟨rfl, rfl⟩
      exact hne (by simp [Sym2.eq_swap])
  · rintro ⟨hij, hi, hj, h1, h2⟩
    refine ⟨⟨hij, hi, hj⟩, ?_⟩
    rintro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact h1 ⟨Sum.inr.inj e1, Sum.inr.inj e2⟩
    · exact h2 ⟨Sum.inr.inj e1, Sum.inr.inj e2⟩



lemma exists_ne_pair {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  have hcard : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h2 : ({a, b} : Finset (Fin n)).card ≤ 2 := by
      by_cases hab : a = b
      · simp [hab]
      · rw [Finset.card_pair hab]
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨c, fun h => hc (by rw [h]; simp), fun h => hc (by rw [h]; simp)⟩

set_option maxHeartbeats 2000000 in
lemma weight_ge_leaf_LL (a : Fin n) (ha : a ≠ 0) (i j : Fin n) (hij : i ≠ j) :
    weight ((Hleaf a).edist (Sum.inl i) (Sum.inl j)) ≥
      weight ((KS n).edist (Sum.inl i) (Sum.inl j)) - δleaf a (Sum.inl i) (Sum.inl j) := by
  have hδ : δleaf a (Sum.inl i) (Sum.inl j) = 0 := rfl
  rw [hδ, sub_zero]
  by_cases h0 : i = 0 ∨ j = 0
  · have hm : (KS n).edist (Sum.inl i) (Sum.inl j) = 1 := by
      rw [KS_edist_inl_inl]; simp [hij, h0]
    have hle : (Hleaf a).edist (Sum.inl i) (Sum.inl j) ≤ 1 := by
      have hw : (Hleaf a).Adj (Sum.inl i) (Sum.inl j) := by
        rw [Hleaf_adj_inl_inl]; exact ⟨hij, h0⟩
      simpa using edist_le (Walk.cons hw .nil)
    rw [edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
    norm_num [weight_one]
  · have hi : i ≠ 0 := fun h => h0 (Or.inl h)
    have hj : j ≠ 0 := fun h => h0 (Or.inr h)
    have hm : (KS n).edist (Sum.inl i) (Sum.inl j) = 2 := by
      rw [KS_edist_inl_inl]; simp [hij, h0]
    have hle : (Hleaf a).edist (Sum.inl i) (Sum.inl j) ≤ 2 := by
      exact edist_le_two (H := Hleaf a) (y := Sum.inl 0)
        (by rw [Hleaf_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
        (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm hj, Or.inl rfl⟩)
    rw [edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
    norm_num [weight_two]

set_option maxHeartbeats 2000000 in
lemma weight_ge_leaf_LR (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) (i j : Fin n) :
    weight ((Hleaf a).edist (Sum.inl i) (Sum.inr j)) ≥
      weight ((KS n).edist (Sum.inl i) (Sum.inr j)) - δleaf a (Sum.inl i) (Sum.inr j) := by
  obtain ⟨c, hc0, hca⟩ := exists_ne_pair hn (0 : Fin n) a
  by_cases hia : i = a
  · rw [hia]
    by_cases hja : j = a
    · rw [hja]
      have hδ : δleaf a (Sum.inl a) (Sum.inr a) = 7/16 := by simp [δleaf]
      have hm : (KS n).edist (Sum.inl a) (Sum.inr a) = 1 := by
        rw [KS_edist_inl_inr]; simp
      have hle : (Hleaf a).edist (Sum.inl a) (Sum.inr a) ≤ 4 :=
        edist_le_four (H := Hleaf a) (y := Sum.inl 0) (z := Sum.inl c) (w := Sum.inr c)
          (by rw [Hleaf_adj_inl_inl]; exact ⟨ha, Or.inr rfl⟩)
          (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm hc0, Or.inl rfl⟩)
          (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hca⟩)
          (by rw [Hleaf_adj_inr_inr]; exact ⟨hca, hc0, ha⟩)
      rw [hδ, hm]
      calc weight ((Hleaf a).edist (Sum.inl a) (Sum.inr a))
          ≥ weight 4 := weight_anti hle
        _ = weight (1:ℕ∞) - 7/16 := by rw [weight_four, weight_one]; norm_num
    · by_cases hj0 : j = 0
      · rw [hj0]
        have hδ : δleaf a (Sum.inl a) (Sum.inr 0) = 0 := by
          simp [δleaf, ha, hja, hj0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inl a) (Sum.inr 0) = 2 := by
          rw [KS_edist_inl_inr]; simp [ha, Ne.symm ha]
        have hle : (Hleaf a).edist (Sum.inl a) (Sum.inr 0) ≤ 2 :=
          edist_le_two (H := Hleaf a) (y := Sum.inl 0)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨ha, Or.inr rfl⟩)
            (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, Ne.symm ha⟩)
        rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
        norm_num [weight_two]
      · have hδ : δleaf a (Sum.inl a) (Sum.inr j) = 1/8 := by
          simp [δleaf, ha, hja, hj0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inl a) (Sum.inr j) = 2 := by
          rw [KS_edist_inl_inr]; simp [hja, Ne.symm hja]
        have hle : (Hleaf a).edist (Sum.inl a) (Sum.inr j) ≤ 3 :=
          edist_le_three (H := Hleaf a) (y := Sum.inl 0) (z := Sum.inl j)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨ha, Or.inr rfl⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm hj0, Or.inl rfl⟩)
            (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hja⟩)
        rw [hδ, hm]
        calc weight ((Hleaf a).edist (Sum.inl a) (Sum.inr j))
            ≥ weight 3 := weight_anti hle
          _ = weight (2:ℕ∞) - 1/8 := by rw [weight_three, weight_two]; norm_num
  · by_cases hi0 : i = 0
    · rw [hi0]
      by_cases hja : j = a
      · rw [hja]
        have hδ : δleaf a (Sum.inl 0) (Sum.inr a) = 1/8 := by
          simp [δleaf, ha, hia, hi0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inl 0) (Sum.inr a) = 2 := by
          rw [KS_edist_inl_inr]; simp [ha, Ne.symm ha]
        have hle : (Hleaf a).edist (Sum.inl 0) (Sum.inr a) ≤ 3 :=
          edist_le_three (H := Hleaf a) (y := Sum.inl c) (z := Sum.inr c)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm hc0, Or.inl rfl⟩)
            (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hca⟩)
            (by rw [Hleaf_adj_inr_inr]; exact ⟨hca, hc0, ha⟩)
        rw [hδ, hm]
        calc weight ((Hleaf a).edist (Sum.inl 0) (Sum.inr a))
            ≥ weight 3 := weight_anti hle
          _ = weight (2:ℕ∞) - 1/8 := by rw [weight_three, weight_two]; norm_num
      · by_cases hj0 : j = 0
        · rw [hj0]
          have hδ : δleaf a (Sum.inl 0) (Sum.inr 0) = 0 := by
            simp [δleaf, ha, hia, hi0, hja, hj0, Ne.symm ha]
          have hm : (KS n).edist (Sum.inl 0) (Sum.inr 0) = 1 := by
            rw [KS_edist_inl_inr]; simp
          have hle : (Hleaf a).edist (Sum.inl 0) (Sum.inr 0) ≤ 1 := by
            have hw : (Hleaf a).Adj (Sum.inl 0) (Sum.inr 0) := by
              rw [Hleaf_adj_inl_inr]; exact ⟨rfl, Ne.symm ha⟩
            simpa using edist_le (Walk.cons hw .nil)
          rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
          norm_num [weight_one]
        · have hδ : δleaf a (Sum.inl 0) (Sum.inr j) = 0 := by
            simp [δleaf, ha, hia, hi0, hja, hj0, Ne.symm ha]
          have hm : (KS n).edist (Sum.inl 0) (Sum.inr j) = 2 := by
            rw [KS_edist_inl_inr]; simp [hj0, Ne.symm hj0]
          have hle : (Hleaf a).edist (Sum.inl 0) (Sum.inr j) ≤ 2 :=
            edist_le_two (H := Hleaf a) (y := Sum.inl j)
              (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm hj0, Or.inl rfl⟩)
              (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hja⟩)
          rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
          norm_num [weight_two]
    · by_cases hja : j = a
      · rw [hja]
        have hδ : δleaf a (Sum.inl i) (Sum.inr a) = 0 := by
          simp [δleaf, ha, hia, hi0, hja, Ne.symm ha]
        have hm : (KS n).edist (Sum.inl i) (Sum.inr a) = 2 := by
          rw [KS_edist_inl_inr]; simp [hia, Ne.symm hia]
        have hle : (Hleaf a).edist (Sum.inl i) (Sum.inr a) ≤ 2 :=
          edist_le_two (H := Hleaf a) (y := Sum.inr i)
            (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hia⟩)
            (by rw [Hleaf_adj_inr_inr]; exact ⟨fun h => hia h, hi0, ha⟩)
        rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
        norm_num [weight_two]
      · by_cases hij : i = j
        · rw [hij]
          have hδ : δleaf a (Sum.inl j) (Sum.inr j) = 0 := by
            simp [δleaf, ha, hia, hja, Ne.symm ha]
          have hm : (KS n).edist (Sum.inl j) (Sum.inr j) = 1 := by
            rw [KS_edist_inl_inr]; simp
          have hle : (Hleaf a).edist (Sum.inl j) (Sum.inr j) ≤ 1 := by
            have hw : (Hleaf a).Adj (Sum.inl j) (Sum.inr j) := by
              rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hja⟩
            simpa using edist_le (Walk.cons hw .nil)
          rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
          norm_num [weight_one]
        · by_cases hj0 : j = 0
          · rw [hj0]
            have hδ : δleaf a (Sum.inl i) (Sum.inr 0) = 0 := by
              simp [δleaf, ha, hia, hi0, hja, hj0, Ne.symm ha]
            have hm : (KS n).edist (Sum.inl i) (Sum.inr 0) = 2 := by
              rw [KS_edist_inl_inr]; simp [hi0, Ne.symm hi0]
            have hle : (Hleaf a).edist (Sum.inl i) (Sum.inr 0) ≤ 2 :=
              edist_le_two (H := Hleaf a) (y := Sum.inl 0)
                (by rw [Hleaf_adj_inl_inl]; exact ⟨hi0, Or.inr rfl⟩)
                (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, Ne.symm ha⟩)
            rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
            norm_num [weight_two]
          · have hδ : δleaf a (Sum.inl i) (Sum.inr j) = 0 := by
              simp [δleaf, ha, hia, hi0, hja, hj0, Ne.symm ha]
            have hm : (KS n).edist (Sum.inl i) (Sum.inr j) = 2 := by
              rw [KS_edist_inl_inr]; simp [hij, Ne.symm hij]
            have hle : (Hleaf a).edist (Sum.inl i) (Sum.inr j) ≤ 2 :=
              edist_le_two (H := Hleaf a) (y := Sum.inr i)
                (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hia⟩)
                (by rw [Hleaf_adj_inr_inr]; exact ⟨hij, hi0, hj0⟩)
            rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
            norm_num [weight_two]
set_option maxHeartbeats 2000000 in
lemma weight_ge_leaf_RL (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) (i j : Fin n) :
    weight ((Hleaf a).edist (Sum.inr i) (Sum.inl j)) ≥
      weight ((KS n).edist (Sum.inr i) (Sum.inl j)) - δleaf a (Sum.inr i) (Sum.inl j) := by
  obtain ⟨c, hc0, hca⟩ := exists_ne_pair hn (0 : Fin n) a
  by_cases hia : i = a
  · rw [hia]
    by_cases hja : j = a
    · rw [hja]
      have hδ : δleaf a (Sum.inr a) (Sum.inl a) = 7/16 := by simp [δleaf]
      have hm : (KS n).edist (Sum.inr a) (Sum.inl a) = 1 := by
        rw [KS_edist_inr_inl']; simp
      have hle : (Hleaf a).edist (Sum.inr a) (Sum.inl a) ≤ 4 :=
        edist_le_four (H := Hleaf a) (y := Sum.inr c) (z := Sum.inl c) (w := Sum.inl 0)
          (by rw [Hleaf_adj_inr_inr]; exact ⟨fun h => hca h.symm, ha, hc0⟩)
          (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hca⟩)
          (by rw [Hleaf_adj_inl_inl]; exact ⟨hc0, Or.inr rfl⟩)
          (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm ha, Or.inl rfl⟩)
      rw [hδ, hm]
      calc weight ((Hleaf a).edist (Sum.inr a) (Sum.inl a))
          ≥ weight 4 := weight_anti hle
        _ = weight (1:ℕ∞) - 7/16 := by rw [weight_four, weight_one]; norm_num
    · by_cases hj0 : j = 0
      · rw [hj0]
        have hδ : δleaf a (Sum.inr a) (Sum.inl 0) = 1/8 := by
          simp [δleaf, ha, hja, hj0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr a) (Sum.inl 0) = 2 := by
          rw [KS_edist_inr_inl']; simp [ha, Ne.symm ha]
        have hle : (Hleaf a).edist (Sum.inr a) (Sum.inl 0) ≤ 3 :=
          edist_le_three (H := Hleaf a) (y := Sum.inr c) (z := Sum.inl c)
            (by rw [Hleaf_adj_inr_inr]; exact ⟨fun h => hca h.symm, ha, hc0⟩)
            (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hca⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨hc0, Or.inr rfl⟩)
        rw [hδ, hm]
        calc weight ((Hleaf a).edist (Sum.inr a) (Sum.inl 0))
            ≥ weight 3 := weight_anti hle
          _ = weight (2:ℕ∞) - 1/8 := by rw [weight_three, weight_two]; norm_num
      · have hδ : δleaf a (Sum.inr a) (Sum.inl j) = 0 := by
          simp [δleaf, ha, hja, hj0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr a) (Sum.inl j) = 2 := by
          rw [KS_edist_inr_inl']; simp [hja, Ne.symm hja]
        have hle : (Hleaf a).edist (Sum.inr a) (Sum.inl j) ≤ 2 :=
          edist_le_two (H := Hleaf a) (y := Sum.inr j)
            (by rw [Hleaf_adj_inr_inr]; exact ⟨fun h => hja h.symm, ha, hj0⟩)
            (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hja⟩)
        rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
        norm_num [weight_two]
  · by_cases hi0 : i = 0
    · rw [hi0]
      by_cases hj0 : j = 0
      · rw [hj0]
        have hδ : δleaf a (Sum.inr 0) (Sum.inl 0) = 0 := by
          simp [δleaf, ha, hia, hi0, hj0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr 0) (Sum.inl 0) = 1 := by
          rw [KS_edist_inr_inl']; simp
        have hle : (Hleaf a).edist (Sum.inr 0) (Sum.inl 0) ≤ 1 := by
          have hw : (Hleaf a).Adj (Sum.inr 0) (Sum.inl 0) := by
            rw [Hleaf_adj_inr_inl]; exact ⟨rfl, Ne.symm ha⟩
          simpa using edist_le (Walk.cons hw .nil)
        rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
        norm_num [weight_one]
      · have hδ : δleaf a (Sum.inr 0) (Sum.inl j) = 0 := by
          simp [δleaf, ha, hia, hi0, hj0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr 0) (Sum.inl j) = 2 := by
          rw [KS_edist_inr_inl']; simp [hj0, Ne.symm hj0]
        have hle : (Hleaf a).edist (Sum.inr 0) (Sum.inl j) ≤ 2 :=
          edist_le_two (H := Hleaf a) (y := Sum.inl 0)
            (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, Ne.symm ha⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm hj0, Or.inl rfl⟩)
        rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
        norm_num [weight_two]
    · by_cases hja : j = a
      · rw [hja]
        have hδ : δleaf a (Sum.inr i) (Sum.inl a) = 1/8 := by
          simp [δleaf, ha, hia, hi0, hja, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr i) (Sum.inl a) = 2 := by
          rw [KS_edist_inr_inl']; simp [hia, Ne.symm hia]
        have hle : (Hleaf a).edist (Sum.inr i) (Sum.inl a) ≤ 3 :=
          edist_le_three (H := Hleaf a) (y := Sum.inl i) (z := Sum.inl 0)
            (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hia⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨hi0, Or.inr rfl⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm ha, Or.inl rfl⟩)
        rw [hδ, hm]
        calc weight ((Hleaf a).edist (Sum.inr i) (Sum.inl a))
            ≥ weight 3 := weight_anti hle
          _ = weight (2:ℕ∞) - 1/8 := by rw [weight_three, weight_two]; norm_num
      · by_cases hij : i = j
        · rw [hij]
          have hδ : δleaf a (Sum.inr j) (Sum.inl j) = 0 := by
            simp [δleaf, ha, hia, hja, Ne.symm ha]
          have hm : (KS n).edist (Sum.inr j) (Sum.inl j) = 1 := by
            rw [KS_edist_inr_inl']; simp
          have hle : (Hleaf a).edist (Sum.inr j) (Sum.inl j) ≤ 1 := by
            have hw : (Hleaf a).Adj (Sum.inr j) (Sum.inl j) := by
              rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hja⟩
            simpa using edist_le (Walk.cons hw .nil)
          rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
          norm_num [weight_one]
        · by_cases hj0 : j = 0
          · rw [hj0]
            have hδ : δleaf a (Sum.inr i) (Sum.inl 0) = 0 := by
              simp [δleaf, ha, hia, hi0, hja, hj0, Ne.symm ha]
            have hm : (KS n).edist (Sum.inr i) (Sum.inl 0) = 2 := by
              rw [KS_edist_inr_inl']; simp [hi0, Ne.symm hi0]
            have hle : (Hleaf a).edist (Sum.inr i) (Sum.inl 0) ≤ 2 :=
              edist_le_two (H := Hleaf a) (y := Sum.inl i)
                (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hia⟩)
                (by rw [Hleaf_adj_inl_inl]; exact ⟨hi0, Or.inr rfl⟩)
            rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
            norm_num [weight_two]
          · have hδ : δleaf a (Sum.inr i) (Sum.inl j) = 0 := by
              simp [δleaf, ha, hia, hi0, hja, hj0, Ne.symm ha]
            have hm : (KS n).edist (Sum.inr i) (Sum.inl j) = 2 := by
              rw [KS_edist_inr_inl']; simp [hij, Ne.symm hij]
            have hle : (Hleaf a).edist (Sum.inr i) (Sum.inl j) ≤ 2 :=
              edist_le_two (H := Hleaf a) (y := Sum.inr j)
                (by rw [Hleaf_adj_inr_inr]; exact ⟨hij, hi0, hj0⟩)
                (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hja⟩)
            rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
            norm_num [weight_two]
set_option maxHeartbeats 2000000 in
lemma weight_ge_leaf_RR (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) (i j : Fin n) (hij : i ≠ j) :
    weight ((Hleaf a).edist (Sum.inr i) (Sum.inr j)) ≥
      weight ((KS n).edist (Sum.inr i) (Sum.inr j)) - δleaf a (Sum.inr i) (Sum.inr j) := by
  obtain ⟨c, hc0, hca⟩ := exists_ne_pair hn (0 : Fin n) a
  by_cases h0 : i = 0 ∨ j = 0
  · rcases h0 with hi0 | hj0
    · rw [hi0]
      by_cases hja : j = a
      · rw [hja]
        have hδ : δleaf a (Sum.inr 0) (Sum.inr a) = 1/16 := by
          simp [δleaf, ha, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr 0) (Sum.inr a) = 3 := by
          rw [KS_edist_inr_inr]; simp [ha, Ne.symm ha]
        have hle : (Hleaf a).edist (Sum.inr 0) (Sum.inr a) ≤ 4 :=
          edist_le_four (H := Hleaf a) (y := Sum.inl 0) (z := Sum.inl c) (w := Sum.inr c)
            (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, Ne.symm ha⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm hc0, Or.inl rfl⟩)
            (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hca⟩)
            (by rw [Hleaf_adj_inr_inr]; exact ⟨hca, hc0, ha⟩)
        rw [hδ, hm]
        calc weight ((Hleaf a).edist (Sum.inr 0) (Sum.inr a))
            ≥ weight 4 := weight_anti hle
          _ = weight (3:ℕ∞) - 1/16 := by rw [weight_four, weight_three]; norm_num
      · have hj0 : j ≠ 0 := fun h => hij (by rw [hi0, h])
        have hδ : δleaf a (Sum.inr 0) (Sum.inr j) = 0 := by
          simp [δleaf, ha, hja, hj0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr 0) (Sum.inr j) = 3 := by
          rw [KS_edist_inr_inr]; simp [hja, Ne.symm hja, hj0, Ne.symm hj0]
        have hle : (Hleaf a).edist (Sum.inr 0) (Sum.inr j) ≤ 3 :=
          edist_le_three (H := Hleaf a) (y := Sum.inl 0) (z := Sum.inl j)
            (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, Ne.symm ha⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨Ne.symm hj0, Or.inl rfl⟩)
            (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, hja⟩)
        rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
        norm_num [weight_three]
    · rw [hj0]
      by_cases hia : i = a
      · rw [hia]
        have hδ : δleaf a (Sum.inr a) (Sum.inr 0) = 1/16 := by
          simp [δleaf, ha, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr a) (Sum.inr 0) = 3 := by
          rw [KS_edist_inr_inr]; simp [ha, Ne.symm ha]
        have hle : (Hleaf a).edist (Sum.inr a) (Sum.inr 0) ≤ 4 :=
          edist_le_four (H := Hleaf a) (y := Sum.inr c) (z := Sum.inl c) (w := Sum.inl 0)
            (by rw [Hleaf_adj_inr_inr]; exact ⟨fun h => hca h.symm, ha, hc0⟩)
            (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hca⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨hc0, Or.inr rfl⟩)
            (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, Ne.symm ha⟩)
        rw [hδ, hm]
        calc weight ((Hleaf a).edist (Sum.inr a) (Sum.inr 0))
            ≥ weight 4 := weight_anti hle
          _ = weight (3:ℕ∞) - 1/16 := by rw [weight_four, weight_three]; norm_num
      · have hi0 : i ≠ 0 := fun h => hij (by rw [hj0, h])
        have hδ : δleaf a (Sum.inr i) (Sum.inr 0) = 0 := by
          simp [δleaf, ha, hia, hi0, Ne.symm ha]
        have hm : (KS n).edist (Sum.inr i) (Sum.inr 0) = 3 := by
          rw [KS_edist_inr_inr]; simp [hia, Ne.symm hia, hi0, Ne.symm hi0]
        have hle : (Hleaf a).edist (Sum.inr i) (Sum.inr 0) ≤ 3 :=
          edist_le_three (H := Hleaf a) (y := Sum.inl i) (z := Sum.inl 0)
            (by rw [Hleaf_adj_inr_inl]; exact ⟨rfl, hia⟩)
            (by rw [Hleaf_adj_inl_inl]; exact ⟨hi0, Or.inr rfl⟩)
            (by rw [Hleaf_adj_inl_inr]; exact ⟨rfl, Ne.symm ha⟩)
        rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
        norm_num [weight_three]
  · have hi0 : i ≠ 0 := fun h => h0 (Or.inl h)
    have hj0 : j ≠ 0 := fun h => h0 (Or.inr h)
    have hδ : δleaf a (Sum.inr i) (Sum.inr j) = 0 := by
      simp only [δleaf]
      rw [if_neg (by tauto : ¬ (i = 0 ∧ j = a)), if_neg (by tauto : ¬ (i = a ∧ j = 0))]
    have hm : (KS n).edist (Sum.inr i) (Sum.inr j) = 1 := by
      rw [KS_edist_inr_inr]; simp [hij, h0]
    have hle : (Hleaf a).edist (Sum.inr i) (Sum.inr j) ≤ 1 := by
      have hw : (Hleaf a).Adj (Sum.inr i) (Sum.inr j) := by
        rw [Hleaf_adj_inr_inr]; exact ⟨hij, hi0, hj0⟩
      simpa using edist_le (Walk.cons hw .nil)
    rw [hδ, edist_eq_of_le_walk (Hleaf_le a) hle hm, hm]
    norm_num [weight_one]
lemma sum_ite_two {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (A B C : ℚ) :
    ∑ z : α, (if z = x then A else if z = y then B else C) =
      (Fintype.card α : ℚ) * C + (A - C) + (B - C) := by
  have hpt : ∀ z : α, (if z = x then A else if z = y then B else C) =
      C + (if z = x then A - C else 0) + (if z = y then B - C else 0) := by
    intro z
    by_cases hx : z = x
    · subst hx
      simp [hxy]
    · by_cases hy : z = y
      · subst hy
        simp [hx, Ne.symm hx]
      · simp [hx, hy]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_if_ne_two {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (c : ℚ) :
    ∑ z : α, (if z ≠ x ∧ z ≠ y then c else 0) = (Fintype.card α : ℚ) * c - 2 * c := by
  have hpt : ∀ z : α, (if z ≠ x ∧ z ≠ y then c else 0) =
      c - (if z = x then c else 0) - (if z = y then c else 0) := by
    intro z
    by_cases hx : z = x
    · subst hx
      simp [hxy]
    · by_cases hy : z = y
      · subst hy
        simp [hx, Ne.symm hx]
      · simp [hx, hy]
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- Sum over a finite type where one distinguished element takes one value and the rest another. -/
lemma sum_ite_single {α : Type*} [Fintype α] [DecidableEq α] (x : α) (A B : ℚ) :
    ∑ z : α, (if z = x then A else B) = (Fintype.card α : ℚ) * B + (A - B) := by
  have hpt : ∀ z : α, (if z = x then A else B) = B + (if z = x then A - B else 0) := by
    intro z
    by_cases h : z = x
    · subst h; simp
    · simp [h]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
lemma sum_δleaf_LR (a : Fin n) (ha : a ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, δleaf a (Sum.inl i) (Sum.inr j) =
      ((n : ℚ) / 8 + 5 / 16) := by
  have hpt : ∀ i j : Fin n, δleaf a (Sum.inl i) (Sum.inr j) =
      (if i = a then (if j = a then (7/16 : ℚ) else if j = 0 then 0 else 1/8) else 0)
      + (if i = 0 ∧ j = a then (1/8 : ℚ) else 0) := by
    intro i j
    by_cases hi : i = a
    · subst i
      simp [δleaf, ha]
    · by_cases h0 : i = 0 ∧ j = a
      · rw [if_neg hi, if_pos h0]
        simp [δleaf, hi, h0, ha, Ne.symm ha]
      · rw [if_neg hi, if_neg h0]
        simp [δleaf, hi, h0]
  simp only [hpt, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      (if i = a then (if j = a then (7/16 : ℚ) else if j = 0 then 0 else 1/8) else 0)
      = ∑ j : Fin n, (if j = a then (7/16 : ℚ) else if j = 0 then 0 else 1/8) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = 0 ∧ j = a then (1/8 : ℚ) else 0) = 1/8 := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, (if i = 0 ∧ j = a then (1/8 : ℚ) else 0) =
        (if i = 0 then (1/8 : ℚ) else 0) := by
      intro i
      by_cases hi : i = 0
      · subst hi
        simp [Finset.sum_ite_eq']
      · rw [if_neg hi]
        exact Finset.sum_eq_zero fun j _ => by simp [hi]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h1, h2]
  have hg : ∑ j : Fin n, (if j = a then (7/16 : ℚ) else if j = 0 then 0 else 1/8)
      = (n : ℚ) * (1/8) + (7/16 - 1/8) + (0 - 1/8) := by
    have h := sum_ite_two a (0 : Fin n) ha (7/16 : ℚ) 0 (1/8)
    simpa using h
  rw [hg]
  ring

lemma sum_δleaf_RL (a : Fin n) (ha : a ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, δleaf a (Sum.inr i) (Sum.inl j) =
      ((n : ℚ) / 8 + 5 / 16) := by
  have hpt : ∀ i j : Fin n, δleaf a (Sum.inr i) (Sum.inl j) =
      (if i = a then (if j = a then (7/16 : ℚ) else if j = 0 then 1/8 else 0) else 0)
      + (if i ≠ 0 ∧ i ≠ a ∧ j = a then (1/8 : ℚ) else 0) := by
    intro i j
    by_cases hi : i = a
    · subst i
      have : ¬ (a ≠ 0 ∧ a ≠ a ∧ j = a) := by tauto
      simp [δleaf, ha, this]
    · by_cases hi0 : i = 0
      · subst i
        simp [δleaf, ha]
      · by_cases hja : j = a
        · subst j
          simp [δleaf, hi, hi0]
        · have : ¬ (i ≠ 0 ∧ i ≠ a ∧ j = a) := by tauto
          simp [δleaf, hi, hi0, hja, this]
  simp only [hpt, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      (if i = a then (if j = a then (7/16 : ℚ) else if j = 0 then 1/8 else 0) else 0)
      = ∑ j : Fin n, (if j = a then (7/16 : ℚ) else if j = 0 then 1/8 else 0) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h2 : ∑ i : Fin n, ∑ j : Fin n,
      (if i ≠ 0 ∧ i ≠ a ∧ j = a then (1/8 : ℚ) else 0) =
      (n : ℚ) * (1/8) - 2 * (1/8) := by
    have hswap : ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ 0 ∧ i ≠ a ∧ j = a then (1/8 : ℚ) else 0) =
        ∑ j : Fin n, ∑ i : Fin n,
          (if i ≠ 0 ∧ i ≠ a ∧ j = a then (1/8 : ℚ) else 0) := Finset.sum_comm
    rw [hswap]
    have hinner : ∀ j : Fin n,
        ∑ i : Fin n, (if i ≠ 0 ∧ i ≠ a ∧ j = a then (1/8 : ℚ) else 0) =
        (if j = a then ((n : ℚ) * (1/8) - 2 * (1/8)) else 0) := by
      intro j
      by_cases hj : j = a
      · subst j
        rw [if_pos rfl]
        simpa using sum_if_ne_two (0 : Fin n) a (Ne.symm ha) (1/8)
      · rw [if_neg hj]
        exact Finset.sum_eq_zero fun i _ => by simp [hj]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h1, h2]
  have hg : ∑ j : Fin n, (if j = a then (7/16 : ℚ) else if j = 0 then 1/8 else 0)
      = (n : ℚ) * 0 + (7/16 - 0) + (1/8 - 0) := by
    have h := sum_ite_two a (0 : Fin n) ha (7/16 : ℚ) (1/8) 0
    simpa using h
  rw [hg]
  ring
lemma sum_delta_pair_univ {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (c : ℚ) :
    ∑ u : α, ∑ v : α, (if u = x ∧ v = y then c else 0 : ℚ) = c := by
  have hdiag : ∀ u : α, (if u = x ∧ u = y then c else 0 : ℚ) = 0 := by
    intro u
    by_cases h : u = x
    · subst h; simp [hxy]
    · simp [h]
  calc ∑ u : α, ∑ v : α, (if u = x ∧ v = y then c else 0 : ℚ)
      = ∑ u : α, (∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0 : ℚ)
          + (if u = x ∧ u = y then c else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        exact (Finset.sum_erase_add (Finset.univ)
          (fun v => (if u = x ∧ v = y then c else 0 : ℚ)) (Finset.mem_univ u)).symm
    _ = ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0 : ℚ) := by
        simp [hdiag]
    _ = c := sum_delta_pair x y hxy c

lemma sum_δleaf_RR (a : Fin n) (ha : a ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, δleaf a (Sum.inr i) (Sum.inr j) = 1/8 := by
  have hpt : ∀ i j : Fin n, δleaf a (Sum.inr i) (Sum.inr j) =
      (if i = 0 ∧ j = a then (1/16 : ℚ) else 0)
      + (if i = a ∧ j = 0 then (1/16 : ℚ) else 0) := by
    intro i j
    by_cases h1 : i = 0 ∧ j = a
    · by_cases h2 : i = a ∧ j = 0
      · exfalso; exact ha (by rw [← h1.1, h2.1])
      · simp_all only [δleaf]; norm_num
    · by_cases h2 : i = a ∧ j = 0
      · simp_all only [δleaf]; norm_num
      · simp_all only [δleaf]; norm_num
  simp only [hpt, Finset.sum_add_distrib]
  rw [sum_delta_pair_univ (0 : Fin n) a (Ne.symm ha) (1/16),
      sum_delta_pair_univ a (0 : Fin n) ha (1/16)]
  norm_num

lemma sum_δleaf (a : Fin n) (ha : a ≠ 0) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δleaf a u v =
      ((n : ℚ) + 3) / 4 := by
  have hdiag : ∀ u : Fin n ⊕ Fin n, δleaf a u u = 0 := by
    rintro (i | i)
    · simp [δleaf]
    · have h : ¬ (i = 0 ∧ i = a) := fun hh => ha (by rw [← hh.1, hh.2])
      have h2 : ¬ (i = a ∧ i = 0) := fun hh => h ⟨hh.2, hh.1⟩
      simp_all only [δleaf]; norm_num
  have hfull : ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δleaf a u v =
      ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, δleaf a u v := by
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_erase_add (Finset.univ) (fun v => δleaf a u v) (Finset.mem_univ u),
      hdiag u, add_zero]
  rw [hfull]
  have hLL : ∑ i : Fin n, ∑ j : Fin n, δleaf a (Sum.inl i) (Sum.inl j) = 0 := by
    simp [δleaf]
  have hsplit : ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, δleaf a u v =
      (∑ i : Fin n, ∑ j : Fin n, δleaf a (Sum.inl i) (Sum.inl j))
      + (∑ i : Fin n, ∑ j : Fin n, δleaf a (Sum.inl i) (Sum.inr j))
      + (∑ i : Fin n, ∑ j : Fin n, δleaf a (Sum.inr i) (Sum.inl j))
      + (∑ i : Fin n, ∑ j : Fin n, δleaf a (Sum.inr i) (Sum.inr j)) := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ i : Fin n, ∑ v : Fin n ⊕ Fin n, δleaf a (Sum.inl i) v)
        = ∑ i : Fin n, (∑ j : Fin n, δleaf a (Sum.inl i) (Sum.inl j)
            + ∑ j : Fin n, δleaf a (Sum.inl i) (Sum.inr j)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_sum_type]
    have h2 : (∑ i : Fin n, ∑ v : Fin n ⊕ Fin n, δleaf a (Sum.inr i) v)
        = ∑ i : Fin n, (∑ j : Fin n, δleaf a (Sum.inr i) (Sum.inl j)
            + ∑ j : Fin n, δleaf a (Sum.inr i) (Sum.inr j)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_sum_type]
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  rw [hsplit, hLL, sum_δleaf_LR a ha, sum_δleaf_RL a ha, sum_δleaf_RR a ha]
  ring
lemma weight_ge_leaf (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) :
    ∀ u v : Fin n ⊕ Fin n, u ≠ v →
      weight ((Hleaf a).edist u v) ≥ weight ((KS n).edist u v) - δleaf a u v := by
  intro u v huv
  rcases u with i | i <;> rcases v with j | j
  · exact weight_ge_leaf_LL a ha i j (fun h => huv (by rw [h]))
  · exact weight_ge_leaf_LR hn a ha i j
  · exact weight_ge_leaf_RL hn a ha i j
  · exact weight_ge_leaf_RR hn a ha i j (fun h => huv (by rw [h]))

lemma closeness_ge_leaf (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) :
    closeness (Hleaf a) ≥ closeness (KS n) - ((n : ℚ) + 3) / 4 := by
  have hpoint := weight_ge_leaf hn a ha
  simp only [closeness]
  calc ∑ u, ∑ v ∈ Finset.univ.erase u, weight ((Hleaf a).edist u v)
      ≥ ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((KS n).edist u v) - δleaf a u v) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v hv
        exact hpoint u v (fun h => (Finset.mem_erase.1 hv).1 h.symm)
    _ = ∑ u, ∑ v ∈ Finset.univ.erase u, weight ((KS n).edist u v)
          - ∑ u, ∑ v ∈ Finset.univ.erase u, δleaf a u v := by
        simp only [Finset.sum_sub_distrib]
    _ = closeness (KS n) - ((n : ℚ) + 3) / 4 := by
        rw [sum_δleaf a ha]
        rfl
lemma weight_ge_of_le_charge {V : Type*} {G H : SimpleGraph V} {u v : V} {δ : ℚ}
    (h : weight (G.edist u v) ≤ δ) :
    weight (H.edist u v) ≥ weight (G.edist u v) - δ := by
  have h0 : 0 ≤ weight (H.edist u v) := weight_nonneg _
  linarith
set_option maxHeartbeats 2000000 in
lemma weight_ge_left_LL (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) (i j : Fin n) (hij : i ≠ j) :
    weight ((Hleft a).edist (Sum.inl i) (Sum.inl j)) ≥
      weight ((KS n).edist (Sum.inl i) (Sum.inl j)) - δleft a (Sum.inl i) (Sum.inl j) := by
  obtain ⟨c, hc0, hca⟩ := exists_ne_pair hn (0 : Fin n) a
  by_cases hia : i = a
  · rw [hia]
    by_cases hj0 : j = 0
    · rw [hj0]
      have hδ : δleft a (Sum.inl a) (Sum.inl 0) = 9/16 := by simp [δleft, ha]
      have hm : (KS n).edist (Sum.inl a) (Sum.inl 0) = 1 := by
        rw [KS_edist_inl_inl]; simp [ha, Ne.symm ha]
      exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_one])
    · have hja : j ≠ a := fun h => hij (by rw [hia, h])
      have hδ : δleft a (Sum.inl a) (Sum.inl j) = 1/8 := by
        simp [δleft, ha, Ne.symm ha, hj0, Ne.symm hj0, hja, Ne.symm hja]
      have hm : (KS n).edist (Sum.inl a) (Sum.inl j) = 2 := by
        rw [KS_edist_inl_inl]; simp [hja, Ne.symm hja, ha, Ne.symm ha, hj0]
      have hle : (Hleft a).edist (Sum.inl a) (Sum.inl j) ≤ 3 :=
        edist_le_three (H := Hleft a) (y := Sum.inr a) (z := Sum.inr j)
          (by rw [Hleft_adj_inl_inr])
          (by rw [Hleft_adj_inr_inr]; exact ⟨fun h => hja h.symm, ha, hj0⟩)
          (by rw [Hleft_adj_inr_inl])
      rw [hδ, hm]
      calc weight ((Hleft a).edist (Sum.inl a) (Sum.inl j))
          ≥ weight 3 := weight_anti hle
        _ = weight (2:ℕ∞) - 1/8 := by rw [weight_three, weight_two]; norm_num
  · by_cases hja : j = a
    · rw [hja]
      by_cases hi0 : i = 0
      · rw [hi0]
        have hδ : δleft a (Sum.inl 0) (Sum.inl a) = 9/16 := by simp [δleft, ha, Ne.symm ha]
        have hm : (KS n).edist (Sum.inl 0) (Sum.inl a) = 1 := by
          rw [KS_edist_inl_inl]; simp [ha, Ne.symm ha]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_one])
      · have hδ : δleft a (Sum.inl i) (Sum.inl a) = 1/8 := by
          simp [δleft, ha, Ne.symm ha, hia, Ne.symm hia, hi0, Ne.symm hi0]
        have hm : (KS n).edist (Sum.inl i) (Sum.inl a) = 2 := by
          rw [KS_edist_inl_inl]; simp [hia, Ne.symm hia, hi0, ha]
        have hle : (Hleft a).edist (Sum.inl i) (Sum.inl a) ≤ 3 :=
          edist_le_three (H := Hleft a) (y := Sum.inr i) (z := Sum.inr a)
            (by rw [Hleft_adj_inl_inr])
            (by rw [Hleft_adj_inr_inr]; exact ⟨hia, hi0, ha⟩)
            (by rw [Hleft_adj_inr_inl])
        rw [hδ, hm]
        calc weight ((Hleft a).edist (Sum.inl i) (Sum.inl a))
            ≥ weight 3 := weight_anti hle
          _ = weight (2:ℕ∞) - 1/8 := by rw [weight_three, weight_two]; norm_num
    · by_cases hi0 : i = 0
      · rw [hi0]
        have hj0 : j ≠ 0 := fun h => hij (by rw [hi0, h])
        have hδ : δleft a (Sum.inl 0) (Sum.inl j) = 0 := by simp [δleft, ha, Ne.symm ha, hja, hj0]
        have hm : (KS n).edist (Sum.inl 0) (Sum.inl j) = 1 := by
          rw [KS_edist_inl_inl]; simp [hj0, Ne.symm hj0]
        have hle : (Hleft a).edist (Sum.inl 0) (Sum.inl j) ≤ 1 := by
          have hw : (Hleft a).Adj (Sum.inl 0) (Sum.inl j) := by
            rw [Hleft_adj_inl_inl]
            exact ⟨Ne.symm hj0, Or.inl rfl, fun h => hja h.2, fun h => (Ne.symm ha) h.1⟩
          simpa using edist_le (Walk.cons hw .nil)
        rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
        norm_num [weight_one]
      · by_cases hj0 : j = 0
        · rw [hj0]
          have hδ : δleft a (Sum.inl i) (Sum.inl 0) = 0 := by
            simp [δleft, ha, Ne.symm ha, hia, hi0]
          have hm : (KS n).edist (Sum.inl i) (Sum.inl 0) = 1 := by
            rw [KS_edist_inl_inl]; simp [hi0, Ne.symm hi0]
          have hle : (Hleft a).edist (Sum.inl i) (Sum.inl 0) ≤ 1 := by
            have hw : (Hleft a).Adj (Sum.inl i) (Sum.inl 0) := by
              rw [Hleft_adj_inl_inl]
              exact ⟨hi0, Or.inr rfl, fun h => hi0 h.1, fun h => hia h.1⟩
            simpa using edist_le (Walk.cons hw .nil)
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
          norm_num [weight_one]
        · have hδ : δleft a (Sum.inl i) (Sum.inl j) = 0 := by
            simp [δleft, ha, hia, hja, hi0, hj0]
          have hm : (KS n).edist (Sum.inl i) (Sum.inl j) = 2 := by
            rw [KS_edist_inl_inl]; simp [hij, hia, hja, hi0, hj0]
          have hle : (Hleft a).edist (Sum.inl i) (Sum.inl j) ≤ 2 :=
            edist_le_two (H := Hleft a) (y := Sum.inl 0)
              (by rw [Hleft_adj_inl_inl]
                  exact ⟨hi0, Or.inr rfl, fun h => hi0 h.1, fun h => hia h.1⟩)
              (by rw [Hleft_adj_inl_inl]
                  exact ⟨Ne.symm hj0, Or.inl rfl, fun h => hja h.2, fun h => (Ne.symm ha) h.1⟩)
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
          norm_num [weight_two]
set_option maxHeartbeats 2000000 in
lemma weight_ge_left_LR (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) (i j : Fin n) :
    weight ((Hleft a).edist (Sum.inl i) (Sum.inr j)) ≥
      weight ((KS n).edist (Sum.inl i) (Sum.inr j)) - δleft a (Sum.inl i) (Sum.inr j) := by
  obtain ⟨c, hc0, hca⟩ := exists_ne_pair hn (0 : Fin n) a
  by_cases hi0 : i = 0
  · rw [hi0]
    by_cases hja : j = a
    · rw [hja]
      have hδ : δleft a (Sum.inl 0) (Sum.inr a) = 1/8 := by simp [δleft, ha]
      have hm : (KS n).edist (Sum.inl 0) (Sum.inr a) = 2 := by
        rw [KS_edist_inl_inr]; simp [ha, Ne.symm ha]
      have hle : (Hleft a).edist (Sum.inl 0) (Sum.inr a) ≤ 3 :=
        edist_le_three (H := Hleft a) (y := Sum.inl c) (z := Sum.inr c)
          (by rw [Hleft_adj_inl_inl]
              exact ⟨Ne.symm hc0, Or.inl rfl, fun h => hca h.2, fun h => (Ne.symm ha) h.1⟩)
          (by rw [Hleft_adj_inl_inr])
          (by rw [Hleft_adj_inr_inr]; exact ⟨hca, hc0, ha⟩)
      rw [hδ, hm]
      calc weight ((Hleft a).edist (Sum.inl 0) (Sum.inr a))
          ≥ weight 3 := weight_anti hle
        _ = weight (2:ℕ∞) - 1/8 := by rw [weight_three, weight_two]; norm_num
    · by_cases hj0 : j = 0
      · rw [hj0]
        have hδ : δleft a (Sum.inl 0) (Sum.inr 0) = 0 := by simp [δleft, ha, Ne.symm ha]
        have hm : (KS n).edist (Sum.inl 0) (Sum.inr 0) = 1 := by
          rw [KS_edist_inl_inr]; simp
        have hle : (Hleft a).edist (Sum.inl 0) (Sum.inr 0) ≤ 1 := by
          have hw : (Hleft a).Adj (Sum.inl 0) (Sum.inr 0) := by
            rw [Hleft_adj_inl_inr]
          simpa using edist_le (Walk.cons hw .nil)
        rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
        norm_num [weight_one]
      · have hδ : δleft a (Sum.inl 0) (Sum.inr j) = 0 := by simp [δleft, ha, hja, hj0]
        have hm : (KS n).edist (Sum.inl 0) (Sum.inr j) = 2 := by
          rw [KS_edist_inl_inr]; simp [hj0, Ne.symm hj0]
        have hle : (Hleft a).edist (Sum.inl 0) (Sum.inr j) ≤ 2 :=
          edist_le_two (H := Hleft a) (y := Sum.inl j)
            (by rw [Hleft_adj_inl_inl]
                exact ⟨Ne.symm hj0, Or.inl rfl, fun h => hja h.2, fun h => (Ne.symm ha) h.1⟩)
            (by rw [Hleft_adj_inl_inr])
        rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
        norm_num [weight_two]
  · by_cases hia : i = a
    · rw [hia]
      by_cases hj0 : j = 0
      · rw [hj0]
        have hδ : δleft a (Sum.inl a) (Sum.inr 0) = 1/4 := by simp [δleft, ha]
        have hm : (KS n).edist (Sum.inl a) (Sum.inr 0) = 2 := by
          rw [KS_edist_inl_inr]; simp [ha, Ne.symm ha]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_one, weight_two])
      · have hδ : δleft a (Sum.inl a) (Sum.inr j) = 0 := by simp [δleft, ha, hj0]
        have hm : (KS n).edist (Sum.inl a) (Sum.inr j) = if a = j then 1 else 2 := by
          rw [KS_edist_inl_inr]
        by_cases hja : j = a
        · rw [hja]
          have hδ' : δleft a (Sum.inl a) (Sum.inr a) = 0 := by simp [δleft, ha]
          have hm' : (KS n).edist (Sum.inl a) (Sum.inr a) = 1 := by
            rw [KS_edist_inl_inr]; simp
          have hle : (Hleft a).edist (Sum.inl a) (Sum.inr a) ≤ 1 := by
            have hw : (Hleft a).Adj (Sum.inl a) (Sum.inr a) := by
              rw [Hleft_adj_inl_inr]
            simpa using edist_le (Walk.cons hw .nil)
          rw [hδ', edist_eq_of_le_walk (Hleft_le a) hle hm', hm']
          norm_num [weight_one]
        · have hm' : (KS n).edist (Sum.inl a) (Sum.inr j) = 2 := by
            rw [KS_edist_inl_inr]; simp [hja, Ne.symm hja]
          have hle : (Hleft a).edist (Sum.inl a) (Sum.inr j) ≤ 2 :=
            edist_le_two (H := Hleft a) (y := Sum.inr a)
              (by rw [Hleft_adj_inl_inr])
              (by rw [Hleft_adj_inr_inr]; exact ⟨fun h => hja h.symm, ha, hj0⟩)
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm', hm']
          norm_num [weight_two]
    · by_cases hj0 : j = 0
      · rw [hj0]
        have hδ : δleft a (Sum.inl i) (Sum.inr 0) = 0 := by simp [δleft, ha, Ne.symm ha, hia, hi0]
        have hm : (KS n).edist (Sum.inl i) (Sum.inr 0) = 2 := by
          rw [KS_edist_inl_inr]; simp [hi0]
        have hle : (Hleft a).edist (Sum.inl i) (Sum.inr 0) ≤ 2 :=
          edist_le_two (H := Hleft a) (y := Sum.inl 0)
            (by rw [Hleft_adj_inl_inl]
                exact ⟨hi0, Or.inr rfl, fun h => hi0 h.1, fun h => hia h.1⟩)
            (by rw [Hleft_adj_inl_inr])
        rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
        norm_num [weight_two]
      · by_cases hij : i = j
        · rw [hij]
          have hja' : j ≠ a := fun h => hia (by rw [hij, h])
          have hδ : δleft a (Sum.inl j) (Sum.inr j) = 0 := by simp [δleft, ha, hj0, hja']
          have hm : (KS n).edist (Sum.inl j) (Sum.inr j) = 1 := by
            rw [KS_edist_inl_inr]; simp
          have hle : (Hleft a).edist (Sum.inl j) (Sum.inr j) ≤ 1 := by
            have hw : (Hleft a).Adj (Sum.inl j) (Sum.inr j) := by
              rw [Hleft_adj_inl_inr]
            simpa using edist_le (Walk.cons hw .nil)
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
          norm_num [weight_one]
        · have hδ : δleft a (Sum.inl i) (Sum.inr j) = 0 := by simp [δleft, ha, hia, hi0]
          have hm : (KS n).edist (Sum.inl i) (Sum.inr j) = 2 := by
            rw [KS_edist_inl_inr]; simp [hij]
          have hle : (Hleft a).edist (Sum.inl i) (Sum.inr j) ≤ 2 :=
            edist_le_two (H := Hleft a) (y := Sum.inr i)
              (by rw [Hleft_adj_inl_inr])
              (by rw [Hleft_adj_inr_inr]; exact ⟨hij, hi0, hj0⟩)
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
          norm_num [weight_two]
set_option maxHeartbeats 2000000 in
lemma weight_ge_left_RL (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) (i j : Fin n) :
    weight ((Hleft a).edist (Sum.inr i) (Sum.inl j)) ≥
      weight ((KS n).edist (Sum.inr i) (Sum.inl j)) - δleft a (Sum.inr i) (Sum.inl j) := by
  obtain ⟨c, hc0, hca⟩ := exists_ne_pair hn (0 : Fin n) a
  by_cases hia : i = a
  · rw [hia]
    by_cases hj0 : j = 0
    · rw [hj0]
      have hδ : δleft a (Sum.inr a) (Sum.inl 0) = 1/8 := by simp [δleft, ha]
      have hm : (KS n).edist (Sum.inr a) (Sum.inl 0) = 2 := by
        rw [KS_edist_inr_inl']; simp [ha, Ne.symm ha]
      have hle : (Hleft a).edist (Sum.inr a) (Sum.inl 0) ≤ 3 :=
        edist_le_three (H := Hleft a) (y := Sum.inr c) (z := Sum.inl c)
          (by rw [Hleft_adj_inr_inr]; exact ⟨fun h => hca h.symm, ha, hc0⟩)
          (by rw [Hleft_adj_inr_inl])
          (by rw [Hleft_adj_inl_inl]
              exact ⟨hc0, Or.inr rfl, fun h => hc0 h.1, fun h => hca h.1⟩)
      rw [hδ, hm]
      calc weight ((Hleft a).edist (Sum.inr a) (Sum.inl 0))
          ≥ weight 3 := weight_anti hle
        _ = weight (2:ℕ∞) - 1/8 := by rw [weight_three, weight_two]; norm_num
    · by_cases hja2 : j = a
      · rw [hja2]
        have hδ2 : δleft a (Sum.inr a) (Sum.inl a) = 0 := by simp [δleft, ha]
        have hm : (KS n).edist (Sum.inr a) (Sum.inl a) = 1 := by
          rw [KS_edist_inr_inl']; simp
        have hle : (Hleft a).edist (Sum.inr a) (Sum.inl a) ≤ 1 := by
          have hw : (Hleft a).Adj (Sum.inr a) (Sum.inl a) := by
            rw [Hleft_adj_inr_inl]
          simpa using edist_le (Walk.cons hw .nil)
        rw [hδ2, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
        norm_num [weight_one]
      · have hδ : δleft a (Sum.inr a) (Sum.inl j) = 0 := by
          simp [δleft, ha, hj0, hja2]
        have hm : (KS n).edist (Sum.inr a) (Sum.inl j) = 2 := by
          rw [KS_edist_inr_inl']; simp [hja2, Ne.symm hja2]
        have hle : (Hleft a).edist (Sum.inr a) (Sum.inl j) ≤ 2 :=
          edist_le_two (H := Hleft a) (y := Sum.inr j)
            (by rw [Hleft_adj_inr_inr]; exact ⟨fun h => hja2 h.symm, ha, hj0⟩)
            (by rw [Hleft_adj_inr_inl])
        rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
        norm_num [weight_two]
  · by_cases hi0 : i = 0
    · rw [hi0]
      by_cases hja : j = a
      · rw [hja]
        have hδ : δleft a (Sum.inr 0) (Sum.inl a) = 1/4 := by simp [δleft, ha]
        have hm : (KS n).edist (Sum.inr 0) (Sum.inl a) = 2 := by
          rw [KS_edist_inr_inl']; simp [ha, Ne.symm ha]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_one, weight_two])
      · by_cases hj0 : j = 0
        · rw [hj0]
          have hδ : δleft a (Sum.inr 0) (Sum.inl 0) = 0 := by
            simp only [δleft]; norm_num [Ne.symm ha]
          have hm : (KS n).edist (Sum.inr 0) (Sum.inl 0) = 1 := by
            rw [KS_edist_inr_inl']; simp
          have hle : (Hleft a).edist (Sum.inr 0) (Sum.inl 0) ≤ 1 := by
            have hw : (Hleft a).Adj (Sum.inr 0) (Sum.inl 0) := by
              rw [Hleft_adj_inr_inl]
            simpa using edist_le (Walk.cons hw .nil)
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
          norm_num [weight_one]
        · have hδ : δleft a (Sum.inr 0) (Sum.inl j) = 0 := by simp [δleft, ha, Ne.symm ha, hja, hj0]
          have hm : (KS n).edist (Sum.inr 0) (Sum.inl j) = 2 := by
            rw [KS_edist_inr_inl']; simp [hj0, Ne.symm hj0]
          have hle : (Hleft a).edist (Sum.inr 0) (Sum.inl j) ≤ 2 :=
            edist_le_two (H := Hleft a) (y := Sum.inl 0)
              (by rw [Hleft_adj_inr_inl])
              (by rw [Hleft_adj_inl_inl]
                  exact ⟨Ne.symm hj0, Or.inl rfl, fun h => hja h.2, fun h => (Ne.symm ha) h.1⟩)
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
          norm_num [weight_two]
    · by_cases hj0 : j = 0
      · rw [hj0]
        have hδ : δleft a (Sum.inr i) (Sum.inl 0) = 0 := by simp [δleft, ha, hia, hi0]
        have hm : (KS n).edist (Sum.inr i) (Sum.inl 0) = 2 := by
          rw [KS_edist_inr_inl']; simp [hi0, Ne.symm hi0]
        have hle : (Hleft a).edist (Sum.inr i) (Sum.inl 0) ≤ 2 :=
          edist_le_two (H := Hleft a) (y := Sum.inl i)
            (by rw [Hleft_adj_inr_inl])
            (by rw [Hleft_adj_inl_inl]
                exact ⟨hi0, Or.inr rfl, fun h => hi0 h.1, fun h => hia h.1⟩)
        rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
        norm_num [weight_two]
      · by_cases hij : i = j
        · rw [hij]
          have hja' : j ≠ a := fun h => hia (by rw [hij, h])
          have hδ : δleft a (Sum.inr j) (Sum.inl j) = 0 := by simp [δleft, ha, hja']
          have hm : (KS n).edist (Sum.inr j) (Sum.inl j) = 1 := by
            rw [KS_edist_inr_inl']; simp
          have hle : (Hleft a).edist (Sum.inr j) (Sum.inl j) ≤ 1 := by
            have hw : (Hleft a).Adj (Sum.inr j) (Sum.inl j) := by
              rw [Hleft_adj_inr_inl]
            simpa using edist_le (Walk.cons hw .nil)
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
          norm_num [weight_one]
        · have hδ : δleft a (Sum.inr i) (Sum.inl j) = 0 := by simp [δleft, ha, hia, hi0]
          have hm : (KS n).edist (Sum.inr i) (Sum.inl j) = 2 := by
            rw [KS_edist_inr_inl']; simp [hij]
          have hle : (Hleft a).edist (Sum.inr i) (Sum.inl j) ≤ 2 :=
            edist_le_two (H := Hleft a) (y := Sum.inr j)
              (by rw [Hleft_adj_inr_inr]; exact ⟨hij, hi0, hj0⟩)
              (by rw [Hleft_adj_inr_inl])
          rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
          norm_num [weight_two]

set_option maxHeartbeats 2000000 in
lemma weight_ge_left_RR (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) (i j : Fin n) (hij : i ≠ j) :
    weight ((Hleft a).edist (Sum.inr i) (Sum.inr j)) ≥
      weight ((KS n).edist (Sum.inr i) (Sum.inr j)) - δleft a (Sum.inr i) (Sum.inr j) := by
  obtain ⟨c, hc0, hca⟩ := exists_ne_pair hn (0 : Fin n) a
  by_cases hi0 : i = 0
  · rw [hi0]
    by_cases hja : j = a
    · rw [hja]
      have hδ : δleft a (Sum.inr 0) (Sum.inr a) = 1/8 := by simp [δleft, ha]
      have hm : (KS n).edist (Sum.inr 0) (Sum.inr a) = 3 := by
        rw [KS_edist_inr_inr]; simp [ha, Ne.symm ha]
      exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_three])
    · have hj0 : j ≠ 0 := fun h => hij (by rw [hi0, h])
      have hδ : δleft a (Sum.inr 0) (Sum.inr j) = 0 := by simp [δleft, ha, Ne.symm ha, hja]
      have hm : (KS n).edist (Sum.inr 0) (Sum.inr j) = 3 := by
        rw [KS_edist_inr_inr]; simp [hja, Ne.symm hja, hj0, Ne.symm hj0]
      have hle : (Hleft a).edist (Sum.inr 0) (Sum.inr j) ≤ 3 :=
        edist_le_three (H := Hleft a) (y := Sum.inl 0) (z := Sum.inl j)
          (by rw [Hleft_adj_inr_inl])
          (by rw [Hleft_adj_inl_inl]
              exact ⟨Ne.symm hj0, Or.inl rfl, fun h => hja h.2, fun h => (Ne.symm ha) h.1⟩)
          (by rw [Hleft_adj_inl_inr])
      rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
      norm_num [weight_three]
  · by_cases hj0 : j = 0
    · rw [hj0]
      by_cases hia : i = a
      · rw [hia]
        have hδ : δleft a (Sum.inr a) (Sum.inr 0) = 1/8 := by simp [δleft, ha]
        have hm : (KS n).edist (Sum.inr a) (Sum.inr 0) = 3 := by
          rw [KS_edist_inr_inr]; simp [ha, Ne.symm ha]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_three])
      · have hi : i ≠ 0 := fun h => hij (by rw [h, hj0])
        have hδ : δleft a (Sum.inr i) (Sum.inr 0) = 0 := by simp [δleft, ha, Ne.symm ha, hia, hi]
        have hm : (KS n).edist (Sum.inr i) (Sum.inr 0) = 3 := by
          rw [KS_edist_inr_inr]; simp [hia, Ne.symm hia, hi, Ne.symm hi]
        have hle : (Hleft a).edist (Sum.inr i) (Sum.inr 0) ≤ 3 :=
          edist_le_three (H := Hleft a) (y := Sum.inl i) (z := Sum.inl 0)
            (by rw [Hleft_adj_inr_inl])
            (by rw [Hleft_adj_inl_inl]
                exact ⟨hi, Or.inr rfl, fun h => hi h.1, fun h => hia h.1⟩)
            (by rw [Hleft_adj_inl_inr])
        rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
        norm_num [weight_three]
    · have hδ : δleft a (Sum.inr i) (Sum.inr j) = 0 := by
        simp_all only [δleft]; norm_num
      have hm : (KS n).edist (Sum.inr i) (Sum.inr j) = 1 := by
        rw [KS_edist_inr_inr]; simp [hij, hi0, hj0]
      have hle : (Hleft a).edist (Sum.inr i) (Sum.inr j) ≤ 1 := by
        have hw : (Hleft a).Adj (Sum.inr i) (Sum.inr j) := by
          rw [Hleft_adj_inr_inr]; exact ⟨hij, hi0, hj0⟩
        simpa using edist_le (Walk.cons hw .nil)
      rw [hδ, edist_eq_of_le_walk (Hleft_le a) hle hm, hm]
      norm_num [weight_one]
lemma weight_ge_left (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) :
    ∀ u v : Fin n ⊕ Fin n, u ≠ v →
      weight ((Hleft a).edist u v) ≥ weight ((KS n).edist u v) - δleft a u v := by
  intro u v huv
  rcases u with i | i <;> rcases v with j | j
  · exact weight_ge_left_LL hn a ha i j (fun h => huv (by rw [h]))
  · exact weight_ge_left_LR hn a ha i j
  · exact weight_ge_left_RL hn a ha i j
  · exact weight_ge_left_RR hn a ha i j (fun h => huv (by rw [h]))

lemma sum_δleft_LL (a : Fin n) (ha : a ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, δleft a (Sum.inl i) (Sum.inl j) =
      ((n : ℚ) / 4 + 5 / 8) := by
  simp only [δleft]
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i = 0 ∧ j = a then (9/16 : ℚ) else 0) = 9/16 := by
    rw [sum_delta_pair_univ (0 : Fin n) a (Ne.symm ha) (9/16)]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = a ∧ j = 0 then (9/16 : ℚ) else 0) = 9/16 := by
    rw [sum_delta_pair_univ a (0 : Fin n) ha (9/16)]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (if i = a ∧ j ≠ 0 ∧ j ≠ a then (1/8 : ℚ) else 0) =
      (n : ℚ) * (1/8) - 2 * (1/8) := by
    rw [Finset.sum_eq_single a]
    · simpa using sum_if_ne_two (0 : Fin n) a (Ne.symm ha) (1/8)
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h4 : ∑ i : Fin n, ∑ j : Fin n, (if j = a ∧ i ≠ 0 ∧ i ≠ a then (1/8 : ℚ) else 0) =
      (n : ℚ) * (1/8) - 2 * (1/8) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simpa using sum_if_ne_two (0 : Fin n) a (Ne.symm ha) (1/8)
    · intro j _ hja
      exact Finset.sum_eq_zero fun i _ => by simp [hja]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [h1, h2, h3, h4]
  ring

lemma sum_δleft_LR (a : Fin n) (ha : a ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, δleft a (Sum.inl i) (Sum.inr j) = 3/8 := by
  simp only [δleft, Finset.sum_add_distrib]
  rw [sum_delta_pair_univ (0 : Fin n) a (Ne.symm ha) (1/8),
      sum_delta_pair_univ a (0 : Fin n) ha (1/4)]
  norm_num

lemma sum_δleft_RL (a : Fin n) (ha : a ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, δleft a (Sum.inr i) (Sum.inl j) = 3/8 := by
  simp only [δleft, Finset.sum_add_distrib]
  rw [sum_delta_pair_univ a (0 : Fin n) ha (1/8),
      sum_delta_pair_univ (0 : Fin n) a (Ne.symm ha) (1/4)]
  norm_num

lemma sum_δleft_RR (a : Fin n) (ha : a ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, δleft a (Sum.inr i) (Sum.inr j) = 1/4 := by
  simp only [δleft, Finset.sum_add_distrib]
  rw [sum_delta_pair_univ (0 : Fin n) a (Ne.symm ha) (1/8),
      sum_delta_pair_univ a (0 : Fin n) ha (1/8)]
  norm_num

lemma sum_δleft (a : Fin n) (ha : a ≠ 0) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δleft a u v =
      (2 * (n : ℚ) + 13) / 8 := by
  have hdiag : ∀ u : Fin n ⊕ Fin n, δleft a u u = 0 := by
    rintro (i | i)
    · by_cases hia : i = a
      · rw [hia]; simp [δleft, ha]
      · by_cases hi0 : i = 0
        · rw [hi0]; simp [δleft, ha, Ne.symm ha]
        · simp [δleft, hia, hi0]
    · by_cases hia : i = a
      · rw [hia]; simp [δleft, ha]
      · by_cases hi0 : i = 0
        · rw [hi0]; simp [δleft, ha, Ne.symm ha]
        · simp [δleft, hia, hi0]
  have hfull : ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δleft a u v =
      ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, δleft a u v := by
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_erase_add (Finset.univ) (fun v => δleft a u v) (Finset.mem_univ u),
      hdiag u, add_zero]
  rw [hfull]
  have hsplit : ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, δleft a u v =
      (∑ i : Fin n, ∑ j : Fin n, δleft a (Sum.inl i) (Sum.inl j))
      + (∑ i : Fin n, ∑ j : Fin n, δleft a (Sum.inl i) (Sum.inr j))
      + (∑ i : Fin n, ∑ j : Fin n, δleft a (Sum.inr i) (Sum.inl j))
      + (∑ i : Fin n, ∑ j : Fin n, δleft a (Sum.inr i) (Sum.inr j)) := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ i : Fin n, ∑ v : Fin n ⊕ Fin n, δleft a (Sum.inl i) v)
        = ∑ i : Fin n, (∑ j : Fin n, δleft a (Sum.inl i) (Sum.inl j)
            + ∑ j : Fin n, δleft a (Sum.inl i) (Sum.inr j)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_sum_type]
    have h2 : (∑ i : Fin n, ∑ v : Fin n ⊕ Fin n, δleft a (Sum.inr i) v)
        = ∑ i : Fin n, (∑ j : Fin n, δleft a (Sum.inr i) (Sum.inl j)
            + ∑ j : Fin n, δleft a (Sum.inr i) (Sum.inr j)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_sum_type]
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  rw [hsplit, sum_δleft_LL a ha, sum_δleft_LR a ha, sum_δleft_RL a ha, sum_δleft_RR a ha]
  ring

lemma closeness_ge_left (hn : 3 ≤ n) (a : Fin n) (ha : a ≠ 0) :
    closeness (Hleft a) ≥ closeness (KS n) - (2 * (n : ℚ) + 13) / 8 := by
  have hpoint := weight_ge_left hn a ha
  simp only [closeness]
  calc ∑ u, ∑ v ∈ Finset.univ.erase u, weight ((Hleft a).edist u v)
      ≥ ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((KS n).edist u v) - δleft a u v) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v hv
        exact hpoint u v (fun h => (Finset.mem_erase.1 hv).1 h.symm)
    _ = ∑ u, ∑ v ∈ Finset.univ.erase u, weight ((KS n).edist u v)
          - ∑ u, ∑ v ∈ Finset.univ.erase u, δleft a u v := by
        simp only [Finset.sum_sub_distrib]
    _ = closeness (KS n) - (2 * (n : ℚ) + 13) / 8 := by
        rw [sum_δleft a ha]
        rfl
set_option maxHeartbeats 2000000 in
lemma weight_ge_right_LL (hn : 3 ≤ n) (a b : Fin n) (ha : a ≠ 0) (hab : a ≠ b)
    (i j : Fin n) (hij : i ≠ j) :
    weight ((Hright a b).edist (Sum.inl i) (Sum.inl j)) ≥
      weight ((KS n).edist (Sum.inl i) (Sum.inl j)) - δright a b (Sum.inl i) (Sum.inl j) := by
  have hδ : δright a b (Sum.inl i) (Sum.inl j) = 0 := rfl
  rw [hδ, sub_zero]
  by_cases h0 : i = 0 ∨ j = 0
  · have hm : (KS n).edist (Sum.inl i) (Sum.inl j) = 1 := by
      rw [KS_edist_inl_inl]; simp [hij, h0]
    have hle : (Hright a b).edist (Sum.inl i) (Sum.inl j) ≤ 1 := by
      have hw : (Hright a b).Adj (Sum.inl i) (Sum.inl j) := by
        rw [Hright_adj_inl_inl]; exact ⟨hij, h0⟩
      simpa using edist_le (Walk.cons hw .nil)
    rw [edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
    norm_num [weight_one]
  · have hi : i ≠ 0 := fun h => h0 (Or.inl h)
    have hj : j ≠ 0 := fun h => h0 (Or.inr h)
    have hm : (KS n).edist (Sum.inl i) (Sum.inl j) = 2 := by
      rw [KS_edist_inl_inl]; simp [hij, h0]
    have hle : (Hright a b).edist (Sum.inl i) (Sum.inl j) ≤ 2 :=
      edist_le_two (H := Hright a b) (y := Sum.inl 0)
        (by rw [Hright_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
        (by rw [Hright_adj_inl_inl]; exact ⟨Ne.symm hj, Or.inl rfl⟩)
    rw [edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
    norm_num [weight_two]

set_option maxHeartbeats 2000000 in
lemma weight_ge_right_LR (hn : 3 ≤ n) (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (i j : Fin n) :
    weight ((Hright a b).edist (Sum.inl i) (Sum.inr j)) ≥
      weight ((KS n).edist (Sum.inl i) (Sum.inr j)) - δright a b (Sum.inl i) (Sum.inr j) := by
  by_cases hij : i = j
  · rw [hij]
    have hδ : δright a b (Sum.inl j) (Sum.inr j) = 0 := by
      simp only [δright]
      rw [if_neg (fun h => hab (h.1.symm.trans h.2)),
          if_neg (fun h => hab (h.2.symm.trans h.1))]
      norm_num
    have hm : (KS n).edist (Sum.inl j) (Sum.inr j) = 1 := by
      rw [KS_edist_inl_inr]; simp
    have hle : (Hright a b).edist (Sum.inl j) (Sum.inr j) ≤ 1 := by
      have hw : (Hright a b).Adj (Sum.inl j) (Sum.inr j) := by
        rw [Hright_adj_inl_inr]
      simpa using edist_le (Walk.cons hw .nil)
    rw [hδ, edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
    norm_num [weight_one]
  · by_cases hc : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases hc with hc1 | hc1
      · obtain ⟨hi, hj⟩ := hc1
        rw [hi, hj]
        have hδ : δright a b (Sum.inl a) (Sum.inr b) = 1/4 := by
          simp [δright, hab, Ne.symm hab]
        have hm : (KS n).edist (Sum.inl a) (Sum.inr b) = 2 := by
          rw [KS_edist_inl_inr]; simp [hab, Ne.symm hab]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_two])
      · obtain ⟨hi, hj⟩ := hc1
        rw [hi, hj]
        have hδ : δright a b (Sum.inl b) (Sum.inr a) = 1/4 := by
          simp [δright, hab, Ne.symm hab]
        have hm : (KS n).edist (Sum.inl b) (Sum.inr a) = 2 := by
          rw [KS_edist_inl_inr]; simp [hab, Ne.symm hab]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_two])
    · have hδ : δright a b (Sum.inl i) (Sum.inr j) = 0 := by
        simp only [δright]
        rw [if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))]
        norm_num
      by_cases hi0 : i = 0
      · rw [hi0]
        have hj0 : j ≠ 0 := fun h => hij (by rw [hi0, h])
        have hδ' : δright a b (Sum.inl 0) (Sum.inr j) = 0 := by
          simp only [δright]
          rw [if_neg (fun h => (Ne.symm ha) h.1), if_neg (fun h => (Ne.symm hb) h.1)]
          norm_num
        have hm : (KS n).edist (Sum.inl 0) (Sum.inr j) = 2 := by
          rw [KS_edist_inl_inr]; simp [hj0, Ne.symm hj0]
        have hle : (Hright a b).edist (Sum.inl 0) (Sum.inr j) ≤ 2 :=
          edist_le_two (H := Hright a b) (y := Sum.inl j)
            (by rw [Hright_adj_inl_inl]; exact ⟨Ne.symm hj0, Or.inl rfl⟩)
            (by rw [Hright_adj_inl_inr])
        rw [hδ', edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
        norm_num [weight_two]
      · by_cases hj0 : j = 0
        · rw [hj0]
          have hδ' : δright a b (Sum.inl i) (Sum.inr 0) = 0 := by
            simp only [δright]
            rw [if_neg (fun h => (Ne.symm hb) h.2), if_neg (fun h => ha h.2.symm)]
            norm_num
          have hm : (KS n).edist (Sum.inl i) (Sum.inr 0) = 2 := by
            rw [KS_edist_inl_inr]; simp [hi0]
          have hle : (Hright a b).edist (Sum.inl i) (Sum.inr 0) ≤ 2 :=
            edist_le_two (H := Hright a b) (y := Sum.inl 0)
              (by rw [Hright_adj_inl_inl]; exact ⟨hi0, Or.inr rfl⟩)
              (by rw [Hright_adj_inl_inr])
          rw [hδ', edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
          norm_num [weight_two]
        · have hm : (KS n).edist (Sum.inl i) (Sum.inr j) = 2 := by
            rw [KS_edist_inl_inr]; simp [hij]
          have hle : (Hright a b).edist (Sum.inl i) (Sum.inr j) ≤ 2 :=
            edist_le_two (H := Hright a b) (y := Sum.inr i)
              (by rw [Hright_adj_inl_inr])
              (by rw [Hright_adj_inr_inr hab]
                  exact ⟨hij, hi0, hj0, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩)
          rw [hδ, edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
          norm_num [weight_two]
set_option maxHeartbeats 2000000 in
lemma weight_ge_right_RL (hn : 3 ≤ n) (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (i j : Fin n) :
    weight ((Hright a b).edist (Sum.inr i) (Sum.inl j)) ≥
      weight ((KS n).edist (Sum.inr i) (Sum.inl j)) - δright a b (Sum.inr i) (Sum.inl j) := by
  by_cases hij : i = j
  · rw [hij]
    have hδ : δright a b (Sum.inr j) (Sum.inl j) = 0 := by
      simp only [δright]
      rw [if_neg (fun h => hab (h.1.symm.trans h.2)),
          if_neg (fun h => hab (h.2.symm.trans h.1))]
      norm_num
    have hm : (KS n).edist (Sum.inr j) (Sum.inl j) = 1 := by
      rw [KS_edist_inr_inl']; simp
    have hle : (Hright a b).edist (Sum.inr j) (Sum.inl j) ≤ 1 := by
      have hw : (Hright a b).Adj (Sum.inr j) (Sum.inl j) := by
        rw [Hright_adj_inr_inl]
      simpa using edist_le (Walk.cons hw .nil)
    rw [hδ, edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
    norm_num [weight_one]
  · by_cases hc : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases hc with hc1 | hc1
      · obtain ⟨hi, hj⟩ := hc1
        rw [hi, hj]
        have hδ : δright a b (Sum.inr a) (Sum.inl b) = 1/4 := by
          simp [δright, hab, Ne.symm hab]
        have hm : (KS n).edist (Sum.inr a) (Sum.inl b) = 2 := by
          rw [KS_edist_inr_inl']; simp [hab, Ne.symm hab]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_two])
      · obtain ⟨hi, hj⟩ := hc1
        rw [hi, hj]
        have hδ : δright a b (Sum.inr b) (Sum.inl a) = 1/4 := by
          simp [δright, hab, Ne.symm hab]
        have hm : (KS n).edist (Sum.inr b) (Sum.inl a) = 2 := by
          rw [KS_edist_inr_inl']; simp [hab, Ne.symm hab]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_two])
    · have hδ : δright a b (Sum.inr i) (Sum.inl j) = 0 := by
        simp only [δright]
        rw [if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))]
        norm_num
      by_cases hi0 : i = 0
      · rw [hi0]
        have hj0 : j ≠ 0 := fun h => hij (by rw [hi0, h])
        have hδ' : δright a b (Sum.inr 0) (Sum.inl j) = 0 := by
          simp only [δright]
          rw [if_neg (fun h => (Ne.symm ha) h.1), if_neg (fun h => (Ne.symm hb) h.1)]
          norm_num
        have hm : (KS n).edist (Sum.inr 0) (Sum.inl j) = 2 := by
          rw [KS_edist_inr_inl']; simp [hj0, Ne.symm hj0]
        have hle : (Hright a b).edist (Sum.inr 0) (Sum.inl j) ≤ 2 :=
          edist_le_two (H := Hright a b) (y := Sum.inl 0)
            (by rw [Hright_adj_inr_inl])
            (by rw [Hright_adj_inl_inl]; exact ⟨Ne.symm hj0, Or.inl rfl⟩)
        rw [hδ', edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
        norm_num [weight_two]
      · by_cases hj0 : j = 0
        · rw [hj0]
          have hδ' : δright a b (Sum.inr i) (Sum.inl 0) = 0 := by
            simp only [δright]
            rw [if_neg (fun h => (Ne.symm hb) h.2), if_neg (fun h => ha h.2.symm)]
            norm_num
          have hm : (KS n).edist (Sum.inr i) (Sum.inl 0) = 2 := by
            rw [KS_edist_inr_inl']; simp [hi0, Ne.symm hi0]
          have hle : (Hright a b).edist (Sum.inr i) (Sum.inl 0) ≤ 2 :=
            edist_le_two (H := Hright a b) (y := Sum.inl i)
              (by rw [Hright_adj_inr_inl])
              (by rw [Hright_adj_inl_inl]; exact ⟨hi0, Or.inr rfl⟩)
          rw [hδ', edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
          norm_num [weight_two]
        · have hm : (KS n).edist (Sum.inr i) (Sum.inl j) = 2 := by
            rw [KS_edist_inr_inl']; simp [hij]
          have hle : (Hright a b).edist (Sum.inr i) (Sum.inl j) ≤ 2 :=
            edist_le_two (H := Hright a b) (y := Sum.inr j)
              (by rw [Hright_adj_inr_inr hab]
                  exact ⟨hij, hi0, hj0, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩)
              (by rw [Hright_adj_inr_inl])
          rw [hδ, edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
          norm_num [weight_two]

set_option maxHeartbeats 2000000 in
lemma weight_ge_right_RR (hn : 3 ≤ n) (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (i j : Fin n) (hij : i ≠ j) :
    weight ((Hright a b).edist (Sum.inr i) (Sum.inr j)) ≥
      weight ((KS n).edist (Sum.inr i) (Sum.inr j)) - δright a b (Sum.inr i) (Sum.inr j) := by
  by_cases hi0 : i = 0
  · rw [hi0]
    have hj0 : j ≠ 0 := fun h => hij (by rw [hi0, h])
    have hδ : δright a b (Sum.inr 0) (Sum.inr j) = 0 := by
      simp only [δright]
      rw [if_neg (fun h => (Ne.symm ha) h.1), if_neg (fun h => (Ne.symm hb) h.1)]
      norm_num
    have hm : (KS n).edist (Sum.inr 0) (Sum.inr j) = 3 := by
      rw [KS_edist_inr_inr]; simp [hj0, Ne.symm hj0]
    have hle : (Hright a b).edist (Sum.inr 0) (Sum.inr j) ≤ 3 :=
      edist_le_three (H := Hright a b) (y := Sum.inl 0) (z := Sum.inl j)
        (by rw [Hright_adj_inr_inl])
        (by rw [Hright_adj_inl_inl]; exact ⟨Ne.symm hj0, Or.inl rfl⟩)
        (by rw [Hright_adj_inl_inr])
    rw [hδ, edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
    norm_num [weight_three]
  · by_cases hj0 : j = 0
    · rw [hj0]
      have hδ : δright a b (Sum.inr i) (Sum.inr 0) = 0 := by
        simp only [δright]
        rw [if_neg (fun h => (Ne.symm hb) h.2), if_neg (fun h => ha h.2.symm)]
        norm_num
      have hm : (KS n).edist (Sum.inr i) (Sum.inr 0) = 3 := by
        rw [KS_edist_inr_inr]; simp [hi0, Ne.symm hi0]
      have hle : (Hright a b).edist (Sum.inr i) (Sum.inr 0) ≤ 3 :=
        edist_le_three (H := Hright a b) (y := Sum.inl i) (z := Sum.inl 0)
          (by rw [Hright_adj_inr_inl])
          (by rw [Hright_adj_inl_inl]; exact ⟨hi0, Or.inr rfl⟩)
          (by rw [Hright_adj_inl_inr])
      rw [hδ, edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
      norm_num [weight_three]
    · by_cases hc : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
      · have hδ : δright a b (Sum.inr i) (Sum.inr j) = 1/2 := by
          simp only [δright]
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [hab, Ne.symm hab]
        have hm : (KS n).edist (Sum.inr i) (Sum.inr j) = 1 := by
          rw [KS_edist_inr_inr]; simp [hij, hi0, hj0]
        exact weight_ge_of_le_charge (by rw [hm, hδ]; norm_num [weight_one])
      · have hδ : δright a b (Sum.inr i) (Sum.inr j) = 0 := by
          simp only [δright]
          rw [if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))]
          norm_num
        have hm : (KS n).edist (Sum.inr i) (Sum.inr j) = 1 := by
          rw [KS_edist_inr_inr]; simp [hij, hi0, hj0]
        have hle : (Hright a b).edist (Sum.inr i) (Sum.inr j) ≤ 1 := by
          have hw : (Hright a b).Adj (Sum.inr i) (Sum.inr j) := by
            rw [Hright_adj_inr_inr hab]
            exact ⟨hij, hi0, hj0, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
          simpa using edist_le (Walk.cons hw .nil)
        rw [hδ, edist_eq_of_le_walk (Hright_le a b) hle hm, hm]
        norm_num [weight_one]
lemma weight_ge_right (hn : 3 ≤ n) (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) :
    ∀ u v : Fin n ⊕ Fin n, u ≠ v →
      weight ((Hright a b).edist u v) ≥ weight ((KS n).edist u v) - δright a b u v := by
  intro u v huv
  rcases u with i | i <;> rcases v with j | j
  · exact weight_ge_right_LL hn a b ha hab i j (fun h => huv (by rw [h]))
  · exact weight_ge_right_LR hn a b ha hb hab i j
  · exact weight_ge_right_RL hn a b ha hb hab i j
  · exact weight_ge_right_RR hn a b ha hb hab i j (fun h => huv (by rw [h]))

lemma sum_δright_LR (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∑ i : Fin n, ∑ j : Fin n, δright a b (Sum.inl i) (Sum.inr j) = 1/2 := by
  simp only [δright, Finset.sum_add_distrib]
  rw [sum_delta_pair_univ a b hab (1/4), sum_delta_pair_univ b a (Ne.symm hab) (1/4)]
  norm_num

lemma sum_δright_RL (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∑ i : Fin n, ∑ j : Fin n, δright a b (Sum.inr i) (Sum.inl j) = 1/2 := by
  simp only [δright, Finset.sum_add_distrib]
  rw [sum_delta_pair_univ a b hab (1/4), sum_delta_pair_univ b a (Ne.symm hab) (1/4)]
  norm_num

lemma sum_δright_RR (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∑ i : Fin n, ∑ j : Fin n, δright a b (Sum.inr i) (Sum.inr j) = 1 := by
  simp only [δright, Finset.sum_add_distrib]
  rw [sum_delta_pair_univ a b hab (1/2), sum_delta_pair_univ b a (Ne.symm hab) (1/2)]
  norm_num

lemma sum_δright (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δright a b u v = 2 := by
  have hdiag : ∀ u : Fin n ⊕ Fin n, δright a b u u = 0 := by
    rintro (i | i)
    · rfl
    · simp only [δright]
      rw [if_neg (fun h => hab (h.1.symm.trans h.2)),
          if_neg (fun h => hab (h.2.symm.trans h.1))]
      norm_num
  have hfull : ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δright a b u v =
      ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, δright a b u v := by
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_erase_add (Finset.univ) (fun v => δright a b u v) (Finset.mem_univ u),
      hdiag u, add_zero]
  rw [hfull]
  have hsplit : ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, δright a b u v =
      (∑ i : Fin n, ∑ j : Fin n, δright a b (Sum.inl i) (Sum.inl j))
      + (∑ i : Fin n, ∑ j : Fin n, δright a b (Sum.inl i) (Sum.inr j))
      + (∑ i : Fin n, ∑ j : Fin n, δright a b (Sum.inr i) (Sum.inl j))
      + (∑ i : Fin n, ∑ j : Fin n, δright a b (Sum.inr i) (Sum.inr j)) := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ i : Fin n, ∑ v : Fin n ⊕ Fin n, δright a b (Sum.inl i) v)
        = ∑ i : Fin n, (∑ j : Fin n, δright a b (Sum.inl i) (Sum.inl j)
            + ∑ j : Fin n, δright a b (Sum.inl i) (Sum.inr j)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_sum_type]
    have h2 : (∑ i : Fin n, ∑ v : Fin n ⊕ Fin n, δright a b (Sum.inr i) v)
        = ∑ i : Fin n, (∑ j : Fin n, δright a b (Sum.inr i) (Sum.inl j)
            + ∑ j : Fin n, δright a b (Sum.inr i) (Sum.inr j)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_sum_type]
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hLL : ∑ i : Fin n, ∑ j : Fin n, δright a b (Sum.inl i) (Sum.inl j) = 0 := by
    simp [δright]
  rw [hsplit, hLL, sum_δright_LR a b ha hb hab, sum_δright_RL a b ha hb hab,
    sum_δright_RR a b ha hb hab]
  norm_num

lemma closeness_ge_right (hn : 3 ≤ n) (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) :
    closeness (Hright a b) ≥ closeness (KS n) - 2 := by
  have hpoint := weight_ge_right hn a b ha hb hab
  simp only [closeness]
  calc ∑ u, ∑ v ∈ Finset.univ.erase u, weight ((Hright a b).edist u v)
      ≥ ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((KS n).edist u v) - δright a b u v) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v hv
        exact hpoint u v (fun h => (Finset.mem_erase.1 hv).1 h.symm)
    _ = ∑ u, ∑ v ∈ Finset.univ.erase u, weight ((KS n).edist u v)
          - ∑ u, ∑ v ∈ Finset.univ.erase u, δright a b u v := by
        simp only [Finset.sum_sub_distrib]
    _ = closeness (KS n) - 2 := by
        rw [sum_δright a b ha hb hab]
        rfl
/-- `KS n` with the centre matching edge `L 0 — R 0` deleted. -/
abbrev Hcenter (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) :=
  (KS n).deleteEdges {s(Sum.inl 0, Sum.inr 0)}

lemma Hcenter_le : Hcenter n ≤ KS n := SimpleGraph.deleteEdges_le _

lemma Hcenter_adj {x y : Fin n ⊕ Fin n} :
    (Hcenter n).Adj x y ↔ (KS n).Adj x y ∧ s(x, y) ≠ s(Sum.inl 0, Sum.inr 0) := by
  rw [Hcenter, SimpleGraph.deleteEdges_adj]; simp

lemma Hcenter_adj_inl_inl {i j : Fin n} :
    (Hcenter n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  rw [Hcenter_adj, KS_adj_inl_inl]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hcenter_adj_inl_inr {i j : Fin n} :
    (Hcenter n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j ∧ i ≠ 0 := by
  rw [Hcenter_adj, KS_adj_inl_inr]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    rintro rfl
    exact hne (by simp [h])
  · rintro ⟨rfl, hi⟩
    exact ⟨rfl, by simp [hi]⟩

lemma Hcenter_adj_inr_inl {i j : Fin n} :
    (Hcenter n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j ∧ i ≠ 0 := by
  rw [Hcenter_adj, KS_adj_inr_inl]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    rintro rfl
    exact hne (by simp [h])
  · rintro ⟨rfl, hi⟩
    exact ⟨rfl, by simp [hi]⟩

lemma Hcenter_adj_inr_inr {i j : Fin n} :
    (Hcenter n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 := by
  rw [Hcenter_adj, KS_adj_inr_inr]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by simp⟩

lemma Hcenter_isolated (x : Fin n ⊕ Fin n) : ¬ (Hcenter n).Adj (Sum.inr 0) x := by
  rw [Hcenter_adj]
  rintro ⟨h, hne⟩
  rw [KS_neighbors_center] at h
  subst h
  exact hne (by simp)

lemma Hcenter_edist_inr_top {x : Fin n ⊕ Fin n} (hx : x ≠ Sum.inr 0) :
    (Hcenter n).edist (Sum.inr 0) x = ⊤ := by
  rw [edist_eq_top_of_not_reachable]
  rintro ⟨p⟩
  cases p with
  | nil => exact hx rfl
  | cons h _ => exact Hcenter_isolated _ h

lemma Hcenter_edist_top_inr {x : Fin n ⊕ Fin n} (hx : x ≠ Sum.inr 0) :
    (Hcenter n).edist x (Sum.inr 0) = ⊤ := by
  rw [SimpleGraph.edist_comm]
  exact Hcenter_edist_inr_top hx

lemma KS_edist_inr_zero {j : Fin n} (hj : j ≠ 0) :
    (KS n).edist (Sum.inr 0) (Sum.inr j) = 3 := by
  rw [KS_edist_inr_inr]; simp [hj, Ne.symm hj]

lemma sum_erase_inr {n : ℕ} (a : Fin n) (g : Fin n ⊕ Fin n → ℚ) :
    ∑ v ∈ Finset.univ.erase (Sum.inr a), g v =
      ∑ j : Fin n, g (Sum.inl j) + ∑ j ∈ Finset.univ.erase a, g (Sum.inr j) := by
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin n ⊕ Fin n)) g
    (Finset.mem_univ (Sum.inr a))
  have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun j => g (Sum.inr j))
    (Finset.mem_univ a)
  rw [Fintype.sum_sum_type] at h1
  linarith

lemma row_Hcenter :
    ∑ v ∈ Finset.univ.erase (Sum.inr 0),
        weight ((KS n).edist (Sum.inr 0) v) = (3 * (n : ℚ) + 1) / 8 := by
  rw [sum_erase_inr]
  have h1 : ∑ j : Fin n, weight ((KS n).edist (Sum.inr 0) (Sum.inl j)) =
      ((n : ℚ) + 1) / 4 := by
    have h : ∀ j : Fin n, weight ((KS n).edist (Sum.inr 0) (Sum.inl j)) =
        (if j = 0 then (1 / 2 : ℚ) else 1 / 4) := by
      intro j
      rw [KS_edist_inr_inl']
      by_cases hj : j = 0
      · rw [if_pos (show (0 : Fin n) = j from hj.symm), weight_one, if_pos hj]
      · rw [if_neg (show ¬ ((0 : Fin n) = j) from fun h => hj h.symm), weight_two, if_neg hj]
    rw [Finset.sum_congr rfl fun j _ => h j]
    have h2 : ∀ j : Fin n, (if j = 0 then (1 / 2 : ℚ) else 1 / 4) =
        (1 / 4 : ℚ) + (if j = 0 then 1 / 4 else 0) := by
      intro j; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_ite_eq']
    simp
    ring
  have h2 : ∑ j ∈ Finset.univ.erase (0 : Fin n),
        weight ((KS n).edist (Sum.inr 0) (Sum.inr j)) = ((n : ℚ) - 1) / 8 := by
    have h : ∀ j ∈ Finset.univ.erase (0 : Fin n),
        weight ((KS n).edist (Sum.inr 0) (Sum.inr j)) = (1 / 8 : ℚ) := by
      intro j hj
      rw [KS_edist_inr_zero (Finset.mem_erase.1 hj).1, weight_three]
    rw [Finset.sum_congr rfl h, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn1 : 1 ≤ n := by have := NeZero.pos n; omega
    rw [Nat.cast_sub hn1]
    norm_num
    ring
  rw [h1, h2]
  ring
set_option maxHeartbeats 2000000 in
lemma weight_center_point (u v : Fin n ⊕ Fin n) (huv : u ≠ v) :
    weight ((Hcenter n).edist u v) =
      if u = Sum.inr 0 ∨ v = Sum.inr 0 then 0 else weight ((KS n).edist u v) := by
  by_cases h0 : u = Sum.inr 0 ∨ v = Sum.inr 0
  · rw [if_pos h0]
    rcases h0 with h | h
    · rw [h]
      have hv : v ≠ Sum.inr 0 := by rintro rfl; exact huv (by rw [h])
      rw [Hcenter_edist_inr_top hv, weight_top]
    · rw [h]
      have hu : u ≠ Sum.inr 0 := by rintro rfl; exact huv (by rw [h])
      rw [Hcenter_edist_top_inr hu, weight_top]
  · rw [if_neg h0]
    rcases u with i | i <;> rcases v with j | j
    · -- L-L
      have hd : (Hcenter n).edist (Sum.inl i) (Sum.inl j) =
          (KS n).edist (Sum.inl i) (Sum.inl j) := by
        by_cases hij : i = j
        · exact absurd (by rw [hij] : (Sum.inl i : Fin n ⊕ Fin n) = Sum.inl j) huv
        · by_cases hz : i = 0 ∨ j = 0
          · have hm : (KS n).edist (Sum.inl i) (Sum.inl j) = 1 := by
              rw [KS_edist_inl_inl]; simp [hij, hz]
            have hle : (Hcenter n).edist (Sum.inl i) (Sum.inl j) ≤ 1 := by
              have hw : (Hcenter n).Adj (Sum.inl i) (Sum.inl j) := by
                rw [Hcenter_adj_inl_inl]; exact ⟨hij, hz⟩
              simpa using edist_le (Walk.cons hw .nil)
            exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
          · have hi : i ≠ 0 := fun h => hz (Or.inl h)
            have hj : j ≠ 0 := fun h => hz (Or.inr h)
            have hm : (KS n).edist (Sum.inl i) (Sum.inl j) = 2 := by
              rw [KS_edist_inl_inl]; simp [hij, hz]
            have hle : (Hcenter n).edist (Sum.inl i) (Sum.inl j) ≤ 2 :=
              edist_le_two (H := Hcenter n) (y := Sum.inl 0)
                (by rw [Hcenter_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
                (by rw [Hcenter_adj_inl_inl]; exact ⟨Ne.symm hj, Or.inl rfl⟩)
            exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
      rw [hd]
    · -- L-R
      have hj : j ≠ 0 := by
        rintro rfl; exact h0 (Or.inr rfl)
      have hd : (Hcenter n).edist (Sum.inl i) (Sum.inr j) =
          (KS n).edist (Sum.inl i) (Sum.inr j) := by
        by_cases hij : i = j
        · subst hij
          have hi : i ≠ 0 := by rintro rfl; exact hj rfl
          have hm : (KS n).edist (Sum.inl i) (Sum.inr i) = 1 := by
            rw [KS_edist_inl_inr]; simp
          have hle : (Hcenter n).edist (Sum.inl i) (Sum.inr i) ≤ 1 := by
            have hw : (Hcenter n).Adj (Sum.inl i) (Sum.inr i) := by
              rw [Hcenter_adj_inl_inr]; exact ⟨rfl, hi⟩
            simpa using edist_le (Walk.cons hw .nil)
          exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
        · by_cases hi0 : i = 0
          · rw [hi0]
            have hm : (KS n).edist (Sum.inl 0) (Sum.inr j) = 2 := by
              rw [KS_edist_inl_inr]; simp [hj, Ne.symm hj]
            have hle : (Hcenter n).edist (Sum.inl 0) (Sum.inr j) ≤ 2 :=
              edist_le_two (H := Hcenter n) (y := Sum.inl j)
                (by rw [Hcenter_adj_inl_inl]; exact ⟨Ne.symm hj, Or.inl rfl⟩)
                (by rw [Hcenter_adj_inl_inr]; exact ⟨rfl, hj⟩)
            exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
          · have hm : (KS n).edist (Sum.inl i) (Sum.inr j) = 2 := by
              rw [KS_edist_inl_inr]; simp [hij]
            have hle : (Hcenter n).edist (Sum.inl i) (Sum.inr j) ≤ 2 :=
              edist_le_two (H := Hcenter n) (y := Sum.inr i)
                (by rw [Hcenter_adj_inl_inr]; exact ⟨rfl, hi0⟩)
                (by rw [Hcenter_adj_inr_inr]; exact ⟨hij, hi0, hj⟩)
            exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
      rw [hd]
    · -- R-L
      have hi : i ≠ 0 := by
        rintro rfl; exact h0 (Or.inl rfl)
      have hd : (Hcenter n).edist (Sum.inr i) (Sum.inl j) =
          (KS n).edist (Sum.inr i) (Sum.inl j) := by
        by_cases hij : i = j
        · subst hij
          have hm : (KS n).edist (Sum.inr i) (Sum.inl i) = 1 := by
            rw [KS_edist_inr_inl']; simp
          have hle : (Hcenter n).edist (Sum.inr i) (Sum.inl i) ≤ 1 := by
            have hw : (Hcenter n).Adj (Sum.inr i) (Sum.inl i) := by
              rw [Hcenter_adj_inr_inl]; exact ⟨rfl, hi⟩
            simpa using edist_le (Walk.cons hw .nil)
          exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
        · by_cases hj0 : j = 0
          · rw [hj0]
            have hm : (KS n).edist (Sum.inr i) (Sum.inl 0) = 2 := by
              rw [KS_edist_inr_inl']; simp [hi]
            have hle : (Hcenter n).edist (Sum.inr i) (Sum.inl 0) ≤ 2 :=
              edist_le_two (H := Hcenter n) (y := Sum.inl i)
                (by rw [Hcenter_adj_inr_inl]; exact ⟨rfl, hi⟩)
                (by rw [Hcenter_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
            exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
          · have hm : (KS n).edist (Sum.inr i) (Sum.inl j) = 2 := by
              rw [KS_edist_inr_inl']; simp [hij]
            have hle : (Hcenter n).edist (Sum.inr i) (Sum.inl j) ≤ 2 :=
              edist_le_two (H := Hcenter n) (y := Sum.inr j)
                (by rw [Hcenter_adj_inr_inr]; exact ⟨hij, hi, hj0⟩)
                (by rw [Hcenter_adj_inr_inl]; exact ⟨rfl, hj0⟩)
            exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
      rw [hd]
    · -- R-R
      have hi : i ≠ 0 := by
        rintro rfl; exact h0 (Or.inl rfl)
      have hj : j ≠ 0 := by
        rintro rfl; exact h0 (Or.inr rfl)
      have hd : (Hcenter n).edist (Sum.inr i) (Sum.inr j) =
          (KS n).edist (Sum.inr i) (Sum.inr j) := by
        by_cases hij : i = j
        · exact absurd (by rw [hij] : (Sum.inr i : Fin n ⊕ Fin n) = Sum.inr j) huv
        · have hm : (KS n).edist (Sum.inr i) (Sum.inr j) = 1 := by
            rw [KS_edist_inr_inr]; simp [hij, hi, hj]
          have hle : (Hcenter n).edist (Sum.inr i) (Sum.inr j) ≤ 1 := by
            have hw : (Hcenter n).Adj (Sum.inr i) (Sum.inr j) := by
              rw [Hcenter_adj_inr_inr]; exact ⟨hij, hi, hj⟩
            simpa using edist_le (Walk.cons hw .nil)
          exact (edist_eq_of_le_walk Hcenter_le hle hm).trans hm.symm
      rw [hd]
set_option maxHeartbeats 2000000 in
lemma closeness_center :
    closeness (Hcenter n) = closeness (KS n) - (3 * (n : ℚ) + 1) / 4 := by
  have hpoint := weight_center_point (n := n)
  have hclose : closeness (Hcenter n) = ∑ u, ∑ v ∈ Finset.univ.erase u,
      (if u = Sum.inr 0 ∨ v = Sum.inr 0 then 0 else weight ((KS n).edist u v)) := by
    simp only [closeness]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv =>
      hpoint u v (fun h => (Finset.mem_erase.1 hv).1 h.symm)
  have hsub : ∀ u v : Fin n ⊕ Fin n,
      (if u = Sum.inr 0 ∨ v = Sum.inr 0 then 0 else weight ((KS n).edist u v)) =
      weight ((KS n).edist u v) -
        (if u = Sum.inr 0 ∨ v = Sum.inr 0 then weight ((KS n).edist u v) else 0) := by
    intro u v; split_ifs <;> ring
  have hcol : (∑ u ∈ Finset.univ.erase (Sum.inr 0),
        weight ((KS n).edist u (Sum.inr 0))) =
      ∑ v ∈ Finset.univ.erase (Sum.inr 0), weight ((KS n).edist (Sum.inr 0) v) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [SimpleGraph.edist_comm]
  have hinner : ∀ u ∈ Finset.univ.erase (Sum.inr 0),
      ∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr 0 ∨ v = Sum.inr 0 then weight ((KS n).edist u v) else 0) =
      weight ((KS n).edist u (Sum.inr 0)) := by
    intro u hu
    have hne : u ≠ Sum.inr 0 := (Finset.mem_erase.1 hu).1
    rw [show (∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr 0 ∨ v = Sum.inr 0 then weight ((KS n).edist u v) else 0)) =
        ∑ v ∈ Finset.univ.erase u, (if v = Sum.inr 0 then weight ((KS n).edist u v) else 0) by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = Sum.inr 0
      · rw [if_pos (Or.inr hv), if_pos hv]
      · rw [if_neg (fun h => h.elim (fun h1 => hne h1) hv), if_neg hv]]
    rw [Finset.sum_ite_eq',
      if_pos (Finset.mem_erase.2 ⟨fun h => hne h.symm, Finset.mem_univ _⟩)]
  have hterm : ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr 0),
      ((if (Sum.inr 0 : Fin n ⊕ Fin n) = Sum.inr 0 ∨ v = Sum.inr 0 then
        weight ((KS n).edist (Sum.inr 0) v) else 0) : ℚ) =
      ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr 0),
        weight ((KS n).edist (Sum.inr 0) v) := by
    apply Finset.sum_congr rfl
    intro v _
    simp
  have hdouble : (∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      ((if u = Sum.inr 0 ∨ v = Sum.inr 0 then weight ((KS n).edist u v) else 0) : ℚ)) =
      2 * ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr 0),
        weight ((KS n).edist (Sum.inr 0) v) := by
    rw [← Finset.sum_erase_add (Finset.univ)
      (fun u => ∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr 0 ∨ v = Sum.inr 0 then weight ((KS n).edist u v) else 0))
      (Finset.mem_univ (Sum.inr 0))]
    rw [hterm]
    have : (∑ u ∈ Finset.univ.erase (Sum.inr 0),
        ∑ v ∈ Finset.univ.erase u,
          (if u = Sum.inr 0 ∨ v = Sum.inr 0 then weight ((KS n).edist u v) else 0)) =
        ∑ u ∈ Finset.univ.erase (Sum.inr 0), weight ((KS n).edist u (Sum.inr 0)) :=
      Finset.sum_congr rfl hinner
    rw [this, hcol]
    ring
  rw [hclose]
  calc ∑ u, ∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr 0 ∨ v = Sum.inr 0 then 0 else weight ((KS n).edist u v))
      = ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((KS n).edist u v) -
            (if u = Sum.inr 0 ∨ v = Sum.inr 0 then weight ((KS n).edist u v) else 0)) := by
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsub u v
    _ = closeness (KS n) - 2 * ∑ v ∈ Finset.univ.erase (Sum.inr 0),
          weight ((KS n).edist (Sum.inr 0) v) := by
        simp only [closeness, Finset.sum_sub_distrib]
        rw [hdouble]
    _ = closeness (KS n) - (3 * (n : ℚ) + 1) / 4 := by
        rw [row_Hcenter]
        ring
open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    residual (compPrism (star n)) = (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) := by
  have hC : closeness (compPrism (star n)) = (5 * (n : ℚ) ^ 2 - 2 * n + 1) / 4 := thm6 n
  have h3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  change residual (KS n) = (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ)
  rw [Dangalchev2026.residual]
  refine le_antisymm ?_ ?_
  · -- upper bound: the centre matching edge
    have hmem : s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n)) ∈ (KS n).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact (Dangalchev2026.KS_adj_inl_inr (i := 0) (j := 0)).2 rfl
    have hle := Finset.inf_le
      (s := (KS n).edgeFinset)
      (f := fun e => ((closeness ((KS n).deleteEdges {e}) : ℚ) : WithTop ℚ)) hmem
    refine hle.trans ?_
    change ((closeness (Dangalchev2026.Hcenter n) : ℚ) : WithTop ℚ) ≤
      (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ)
    rw [Dangalchev2026.closeness_center, hC, WithTop.coe_le_coe]
    nlinarith
  · -- lower bound: all edges
    apply Finset.le_inf
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rcases u with i | i <;> rcases v with j | j
      · -- L-L edge
        rw [Dangalchev2026.KS_adj_inl_inl] at he
        obtain ⟨hij, h0⟩ := he
        rcases h0 with hi0 | hj0
        · rw [hi0]
          have hj : j ≠ 0 := fun h => hij (by rw [hi0, h])
          change (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) ≤
            ((closeness (Dangalchev2026.Hleft j) : ℚ) : WithTop ℚ)
          rw [WithTop.coe_le_coe]
          have hb := Dangalchev2026.closeness_ge_left hn j hj
          rw [hC] at hb
          nlinarith
        · rw [hj0]
          have hi : i ≠ 0 := fun h => hij (by rw [h, hj0])
          rw [show s(Sum.inl i, Sum.inl 0) = s(Sum.inl 0, Sum.inl i) from Sym2.eq_swap]
          change (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) ≤
            ((closeness (Dangalchev2026.Hleft i) : ℚ) : WithTop ℚ)
          rw [WithTop.coe_le_coe]
          have hb := Dangalchev2026.closeness_ge_left hn i hi
          rw [hC] at hb
          nlinarith
      · -- L-R edge
        rw [Dangalchev2026.KS_adj_inl_inr] at he
        subst i
        by_cases hj0 : j = 0
        · rw [hj0]
          change (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) ≤
            ((closeness (Dangalchev2026.Hcenter n) : ℚ) : WithTop ℚ)
          rw [WithTop.coe_le_coe]
          have hb := Dangalchev2026.closeness_center (n := n)
          rw [hC] at hb
          nlinarith
        · change (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) ≤
            ((closeness (Dangalchev2026.Hleaf j) : ℚ) : WithTop ℚ)
          rw [WithTop.coe_le_coe]
          have hb := Dangalchev2026.closeness_ge_leaf hn j hj0
          rw [hC] at hb
          nlinarith
      · -- R-L edge
        rw [Dangalchev2026.KS_adj_inr_inl] at he
        subst i
        rw [show s(Sum.inr j, Sum.inl j) = s(Sum.inl j, Sum.inr j) from Sym2.eq_swap]
        by_cases hj0 : j = 0
        · rw [hj0]
          change (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) ≤
            ((closeness (Dangalchev2026.Hcenter n) : ℚ) : WithTop ℚ)
          rw [WithTop.coe_le_coe]
          have hb := Dangalchev2026.closeness_center (n := n)
          rw [hC] at hb
          nlinarith
        · change (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) ≤
            ((closeness (Dangalchev2026.Hleaf j) : ℚ) : WithTop ℚ)
          rw [WithTop.coe_le_coe]
          have hb := Dangalchev2026.closeness_ge_leaf hn j hj0
          rw [hC] at hb
          nlinarith
      · -- R-R edge
        rw [Dangalchev2026.KS_adj_inr_inr] at he
        obtain ⟨hij, hi, hj⟩ := he
        change (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) ≤
          ((closeness (Dangalchev2026.Hright i j) : ℚ) : WithTop ℚ)
        rw [WithTop.coe_le_coe]
        have hb := Dangalchev2026.closeness_ge_right hn i j hi hj hij
        rw [hC] at hb
        nlinarith

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    residual (compPrism (star n)) =
      (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) :=
  Dangalchev2026.solution (n := n) hn
