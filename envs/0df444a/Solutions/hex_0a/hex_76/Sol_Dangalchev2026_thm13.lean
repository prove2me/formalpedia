-- Prove2me | solution 1 for Dangalchev2026.thm13
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T13:19:59.991459+00:00
-- url     : https://prove2.me/submissions/f5d9f21b-3694-456e-9d46-0d7dcae13319

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_7a.hex_a2.Thm_Dangalchev2026_thm12
import Mathlib
set_option autoImplicit false

/-!
# Residual closeness of the complementary prism of a cycle

We prove `Dangalchev2026.thm13`: for `n ≥ 8`,
`residual (compPrism (cycleGraph n)) = (9 n^2 + 2) / 8`.

The proof strategy:
* the closeness of `G = compPrism (cycleGraph n)` is known by `thm12`;
* deleting a matching edge drops the closeness by exactly `(3n-2)/8`;
* deleting any other edge drops it by at most `15/8 < (3n-2)/8`.

The bulk of the file is the distance table of `G` and of `G` with a deleted edge.
-/

namespace Dangalchev2026
open SimpleGraph

/-! ## Basic helpers -/

lemma weight_top : weight (⊤ : ℕ∞) = 0 := by simp [weight]
lemma weight_zero : weight (0 : ℕ∞) = 1 := by norm_num [weight]
lemma weight_one : weight 1 = (1 / 2 : ℚ) := by norm_num [weight]
lemma weight_two : weight 2 = (1 / 4 : ℚ) := by norm_num [weight]
lemma weight_three : weight 3 = (1 / 8 : ℚ) := by norm_num [weight]
lemma weight_four : weight 4 = (1 / 16 : ℚ) := by norm_num [weight]

lemma edist_le_two {W : Type*} {H : SimpleGraph W} {x y z : W} (h1 : H.Adj x y) (h2 : H.Adj y z) :
    H.edist x z ≤ 2 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans (by simp)

lemma edist_le_three {W : Type*} {H : SimpleGraph W} {x y z w : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) : H.edist x w ≤ 3 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))).trans (by simp)

lemma edist_le_four {W : Type*} {H : SimpleGraph W} {x y z w t : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) (h4 : H.Adj w t) :
    H.edist x t ≤ 4 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil))))).trans (by simp)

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

lemma edist_le_three_cases {W : Type*} {H : SimpleGraph W} {x y : W}
    (h : H.edist x y ≤ 3) :
    x = y ∨ H.Adj x y ∨ (∃ w, H.Adj x w ∧ H.Adj w y) ∨
      (∃ w z, H.Adj x w ∧ H.Adj w z ∧ H.Adj z y) := by
  lift H.edist x y to ℕ using ne_top_of_le_ne_top (by simp) h with k hk
  have hk3 : k ≤ 3 := by exact_mod_cast h
  interval_cases k
  · exact Or.inl (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact Or.inr (Or.inl (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm))
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
    cases p with
    | cons h1 p1 =>
      cases p1 with
      | cons h2 p2 =>
        cases p2 with
        | nil => exact Or.inr (Or.inr (Or.inl ⟨_, h1, h2⟩))
        | cons => simp at hp
      | nil => simp at hp
    | nil => simp at hp
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
    cases p with
    | cons h1 p1 =>
      cases p1 with
      | cons h2 p2 =>
        cases p2 with
        | cons h3 p3 =>
          cases p3 with
          | nil => exact Or.inr (Or.inr (Or.inr ⟨_, _, h1, h2, h3⟩))
          | cons => simp at hp
        | nil => simp at hp
      | nil => simp at hp
    | nil => simp at hp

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

/-! ## Cyclic distance on `Fin n` -/

namespace FinAux
lemma val_sub_add_val_sub {n : ℕ} [NeZero n] (i j : Fin n) :
    (i - j).val + (j - i).val = if i = j then 0 else n := by
  by_cases hij : i = j
  · subst hij
    simp [sub_self]
  · rw [if_neg hij]
    have h1 := Fin.intCast_val_sub_eq_sub_add_ite i j
    have h2 := Fin.intCast_val_sub_eq_sub_add_ite j i
    have hsum : ((((i - j).val + (j - i).val : ℕ)) : ℤ) = n := by
      by_cases h : j ≤ i
      · rw [if_pos h] at h1
        rw [if_neg (by omega : ¬ i ≤ j)] at h2
        push_cast
        omega
      · rw [if_neg h] at h1
        rw [if_pos (by omega : i ≤ j)] at h2
        push_cast
        omega
    exact_mod_cast hsum

lemma val_sub_eq {n : ℕ} {i j : Fin n} (h : ¬ j ≤ i) :
    (i - j).val = i.val + n - j.val := by
  have h' := Fin.intCast_val_sub_eq_sub_add_ite i j
  rw [if_neg h] at h'
  have h2 : (((i - j).val : ℤ)) = (((i.val + n - j.val : ℕ)) : ℤ) := by
    rw [h']; omega
  exact_mod_cast h2
end FinAux

variable {n : ℕ} [NeZero n]

/-- Cyclic distance on `Fin n`. -/
def cdist (i j : Fin n) : ℕ := min ((i - j).val) ((j - i).val)

lemma cdist_self (i : Fin n) : cdist i i = 0 := by
  simp [cdist]

lemma cdist_comm (i j : Fin n) : cdist i j = cdist j i := by
  simp [cdist, min_comm]

lemma cdist_zero (j : Fin n) : cdist (0 : Fin n) j = min j.val (n - j.val) := by
  unfold cdist
  by_cases hj : j = 0
  · subst hj; simp
  · have hneg : ((0 : Fin n) - j).val = n - j.val := by
      rw [show (0 : Fin n) - j = -(j) by abel_nf]
      rw [Fin.val_neg, if_neg hj]
    have hpos : (j - (0 : Fin n)).val = j.val := by simp
    rw [hneg, hpos, min_comm]

lemma cdist_eq_zero_iff (i j : Fin n) : cdist i j = 0 ↔ i = j := by
  unfold cdist
  constructor
  · intro h
    have h' : (i - j).val = 0 ∨ (j - i).val = 0 := by
      by_contra hc
      push Not at hc
      have : 0 < min ((i - j).val) ((j - i).val) := lt_min (by omega) (by omega)
      omega
    rcases h' with h' | h'
    · have : i - j = 0 := Fin.ext h'
      exact sub_eq_zero.mp this
    · have : j - i = 0 := Fin.ext h'
      exact (sub_eq_zero.mp this).symm
  · rintro rfl
    exact cdist_self i

lemma val_one_eq (hn : 2 ≤ n) : ((1 : Fin n)).val = 1 := by
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)]

lemma val_two_eq (hn : 3 ≤ n) : ((2 : Fin n)).val = 2 := by
  simp [Nat.mod_eq_of_lt (by omega : 2 < n)]

lemma val_three_eq (hn : 4 ≤ n) : ((3 : Fin n)).val = 3 := by
  simp [Nat.mod_eq_of_lt (by omega : 3 < n)]

lemma val_four_eq (hn : 5 ≤ n) : ((4 : Fin n)).val = 4 := by
  simp [Nat.mod_eq_of_lt (by omega : 4 < n)]

lemma one_add_one_eq (hn : 3 ≤ n) : (1 : Fin n) + 1 = 2 := by
  apply Fin.ext
  rw [Fin.val_add_eq_ite, val_one_eq (by omega), val_two_eq hn]
  have : ¬ n ≤ 1 + 1 := by omega
  rw [if_neg this]

lemma cdist_pos {i j : Fin n} (h : i ≠ j) : 0 < cdist i j := by
  rcases Nat.eq_zero_or_pos (cdist i j) with h0 | h0
  · exact absurd ((cdist_eq_zero_iff i j).1 h0) h
  · exact h0

lemma cdist_le_one_iff (i j : Fin n) :
    cdist i j ≤ 1 ↔ i = j ∨ (i - j).val = 1 ∨ (j - i).val = 1 := by
  unfold cdist
  constructor
  · intro h
    have h' : (i - j).val ≤ 1 ∨ (j - i).val ≤ 1 := by
      by_contra hc
      push Not at hc
      have : 2 ≤ min ((i - j).val) ((j - i).val) := le_min (by omega) (by omega)
      omega
    rcases h' with h' | h'
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h' with h' | h'
      · left
        exact sub_eq_zero.mp (Fin.ext h')
      · right; left; exact h'
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h' with h' | h'
      · left
        exact (sub_eq_zero.mp (Fin.ext h')).symm
      · right; right; exact h'
  · rintro (rfl | h | h)
    · simp
    · exact le_trans (min_le_left _ _) (by omega)
    · exact le_trans (min_le_right _ _) (by omega)

lemma cdist_eq_one_iff (i j : Fin n) :
    cdist i j = 1 ↔ (cycleGraph n).Adj i j := by
  rw [cycleGraph_adj']
  constructor
  · intro h
    have hle : cdist i j ≤ 1 := by omega
    rcases (cdist_le_one_iff i j).1 hle with h0 | h1 | h1
    · subst h0
      rw [cdist_self] at h
      omega
    · exact Or.inl h1
    · exact Or.inr h1
  · intro h
    have hle : cdist i j ≤ 1 := by
      unfold cdist
      rcases h with h | h
      · exact le_trans (min_le_left _ _) (by omega)
      · exact le_trans (min_le_right _ _) (by omega)
    have hne : cdist i j ≠ 0 := by
      intro h0
      have hij := (cdist_eq_zero_iff i j).1 h0
      subst hij
      rcases h with h | h <;> simp at h
    omega

/-- Complement adjacency is equivalent to cyclic distance at least `2`. -/
lemma compl_adj_cdist {i j : Fin n} :
    (cycleGraph n)ᶜ.Adj i j ↔ 2 ≤ cdist i j := by
  rw [compl_adj]
  constructor
  · rintro ⟨hne, hnon⟩
    rcases Nat.lt_or_ge (cdist i j) 2 with h | h
    · have h0 : cdist i j = 0 ∨ cdist i j = 1 := by omega
      rcases h0 with h0 | h0
      · exact absurd ((cdist_eq_zero_iff i j).1 h0) hne
      · exact absurd ((cdist_eq_one_iff i j).1 h0) hnon
    · exact h
  · intro h
    refine ⟨?_, ?_⟩
    · intro hne; subst hne; simp [cdist_self] at h
    · intro hadj
      have h1 : cdist i j = 1 := (cdist_eq_one_iff i j).2 hadj
      omega


lemma cdist_le_two_of_adj_adj (hn : 8 ≤ n) {i j k : Fin n}
    (h1 : (cycleGraph n).Adj i k) (h2 : (cycleGraph n).Adj j k) : cdist i j ≤ 2 := by
  rw [cycleGraph_adj'] at h1 h2
  unfold cdist
  have one_lem : ∀ (a b : Fin n), (a - b).val = 1 → a - b = 1 := by
    intro a b hab
    apply Fin.ext
    rw [hab, val_one_eq (by omega)]
  have key : (i - j).val ≤ 2 ∨ (j - i).val ≤ 2 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left
      have a : i - k = 1 := one_lem i k h1
      have b : j - k = 1 := one_lem j k h2
      have : i - j = 0 := by
        have e : i - j = (i - k) - (j - k) := by abel
        rw [e, a, b]; norm_num
      rw [this, Fin.val_zero]
      exact Nat.zero_le _
    · left
      have a : i - k = 1 := one_lem i k h1
      have b : k - j = 1 := one_lem k j h2
      have : i - j = 2 := by
        have e : i - j = (i - k) + (k - j) := by abel
        rw [e, a, b, one_add_one_eq (by omega)]
      rw [this, val_two_eq (by omega)]
    · right
      have a : k - i = 1 := one_lem k i h1
      have b : j - k = 1 := one_lem j k h2
      have : j - i = 2 := by
        have e : j - i = (j - k) + (k - i) := by abel
        rw [e, b, a, one_add_one_eq (by omega)]
      rw [this, val_two_eq (by omega)]
    · left
      have a : k - i = 1 := one_lem k i h1
      have b : k - j = 1 := one_lem k j h2
      have : i - j = 0 := by
        have e : i - j = (k - j) - (k - i) := by abel
        rw [e, b, a]; norm_num
      rw [this, Fin.val_zero]
      exact Nat.zero_le _
  rcases key with key | key
  · exact le_trans (min_le_left _ _) key
  · exact le_trans (min_le_right _ _) key

/-- A vertex whose cyclic distance from `i` is `2`, giving a common cycle neighbour. -/
lemma exists_common_neighbor_of_cdist_two (hn : 8 ≤ n) {i j : Fin n} (h : cdist i j = 2) :
    ∃ k : Fin n, (cycleGraph n).Adj i k ∧ (cycleGraph n).Adj k j := by
  have key : (i - j).val = 2 ∨ (j - i).val = 2 := by
    unfold cdist at h
    by_contra hc
    push Not at hc
    have : 3 ≤ min ((i - j).val) ((j - i).val) := le_min (by omega) (by omega)
    omega
  rcases key with key | key
  · -- i - j = 2, use k = i - 1
    have h2 : i - j = 2 := by
      apply Fin.ext
      rw [key, val_two_eq (by omega)]
    refine ⟨i - 1, ?_, ?_⟩
    · rw [cycleGraph_adj']
      left
      have : i - (i - 1) = (1 : Fin n) := by abel
      rw [this, val_one_eq (by omega)]
    · rw [cycleGraph_adj']
      left
      have h3 : i - 1 - j = (1 : Fin n) := by
        calc i - 1 - j = (i - j) - 1 := by abel_nf
          _ = 2 - 1 := by rw [h2]
          _ = 1 := by rw [sub_eq_iff_eq_add, one_add_one_eq (by omega)]
      rw [h3, val_one_eq (by omega)]
  · -- j - i = 2, use k = j - 1
    have h2 : j - i = 2 := by
      apply Fin.ext
      rw [key, val_two_eq (by omega)]
    refine ⟨j - 1, ?_, ?_⟩
    · rw [cycleGraph_adj']
      right
      have h3 : j - 1 - i = (1 : Fin n) := by
        calc j - 1 - i = (j - i) - 1 := by abel_nf
          _ = 2 - 1 := by rw [h2]
          _ = 1 := by rw [sub_eq_iff_eq_add, one_add_one_eq (by omega)]
      rw [h3, val_one_eq (by omega)]
    · rw [cycleGraph_adj']
      right
      have : j - (j - 1) = (1 : Fin n) := by abel_nf
      rw [this, val_one_eq (by omega)]

lemma fin_three_gt_zero (hn : 4 ≤ n) : ¬ (3 : Fin n) ≤ 0 := by
  intro h
  rw [Fin.le_iff_val_le_val, val_three_eq hn, Fin.val_zero] at h
  omega

lemma fin_two_gt_zero (hn : 3 ≤ n) : ¬ (2 : Fin n) ≤ 0 := by
  intro h
  rw [Fin.le_iff_val_le_val, val_two_eq hn, Fin.val_zero] at h
  omega

lemma fin_four_gt_zero (hn : 5 ≤ n) : ¬ (4 : Fin n) ≤ 0 := by
  intro h
  rw [Fin.le_iff_val_le_val, val_four_eq hn, Fin.val_zero] at h
  omega

lemma not_le_of_val_lt {i j : Fin n} (h : i.val < j.val) : ¬ j ≤ i := by
  intro hle
  rw [Fin.le_iff_val_le_val] at hle
  omega

lemma le_of_val_le {i j : Fin n} (h : i.val ≤ j.val) : i ≤ j := by
  rwa [Fin.le_iff_val_le_val]

lemma last_eq_neg_one (hn : 2 ≤ n) : ((⟨n - 1, by omega⟩ : Fin n)) = -1 := by
  apply Fin.ext
  show n - 1 = ((-1 : Fin n)).val
  rw [Fin.val_neg]
  rw [if_neg (by
    intro h
    have h' := congrArg Fin.val h
    rw [val_one_eq hn, Fin.val_zero] at h'
    omega)]
  rw [val_one_eq hn]

lemma two_add_one_eq (hn : 4 ≤ n) : (2 : Fin n) + 1 = 3 := by
  apply Fin.ext
  rw [Fin.val_add_eq_ite, val_two_eq (by omega), val_one_eq (by omega),
    val_three_eq (by omega)]
  rw [if_neg (by omega : ¬ n ≤ 2 + 1)]

lemma three_sub_one_eq (hn : 4 ≤ n) : (3 : Fin n) - 1 = 2 := by
  rw [sub_eq_iff_eq_add, two_add_one_eq hn]

lemma three_add_one_eq (hn : 5 ≤ n) : (3 : Fin n) + 1 = 4 := by
  apply Fin.ext
  rw [Fin.val_add_eq_ite, val_three_eq (by omega), val_one_eq (by omega),
    val_four_eq (by omega)]
  rw [if_neg (by omega : ¬ n ≤ 3 + 1)]

lemma four_sub_one_eq (hn : 5 ≤ n) : (4 : Fin n) - 1 = 3 := by
  rw [sub_eq_iff_eq_add, three_add_one_eq hn]

lemma cdist_eq_of_sub_val {i j : Fin n} {k : ℕ} (hk : (i - j).val = k) (hkn : k ≤ n - k) :
    cdist i j = k := by
  by_cases hne : i = j
  · subst hne
    rw [cdist_self]
    simp at hk
    omega
  · have hsum := FinAux.val_sub_add_val_sub i j
    rw [if_neg hne, hk] at hsum
    unfold cdist
    rw [hk]
    have hji : (j - i).val = n - k := by omega
    rw [hji, min_eq_left hkn]

/-- `cdist 0 3 = 3`. -/
lemma cdist_zero_three (hn : 6 ≤ n) : cdist (0 : Fin n) (3 : Fin n) = 3 := by
  rw [cdist_comm]
  apply cdist_eq_of_sub_val (k := 3)
  · have hle : (0 : Fin n) ≤ (3 : Fin n) :=
      le_of_val_le (by rw [val_three_eq (by omega), Fin.val_zero]; omega)
    rw [Fin.sub_val_of_le hle, val_three_eq (by omega), Fin.val_zero]
  · omega

/-- `cdist 1 3 = 2`. -/
lemma cdist_one_three (hn : 6 ≤ n) : cdist (1 : Fin n) (3 : Fin n) = 2 := by
  rw [cdist_comm]
  apply cdist_eq_of_sub_val (k := 2)
  · have hle : (1 : Fin n) ≤ (3 : Fin n) :=
      le_of_val_le (by rw [val_one_eq (by omega), val_three_eq (by omega)]; omega)
    rw [Fin.sub_val_of_le hle, val_three_eq (by omega), val_one_eq (by omega)]
  · omega

/-- `cdist (n-1) 3 = 4`. -/
lemma cdist_last_three (hn : 8 ≤ n) :
    cdist (⟨n - 1, by omega⟩ : Fin n) (3 : Fin n) = 4 := by
  have hcomm : cdist (⟨n - 1, by omega⟩ : Fin n) (3 : Fin n) =
      cdist (3 : Fin n) (⟨n - 1, by omega⟩ : Fin n) := cdist_comm _ _
  rw [hcomm]
  apply cdist_eq_of_sub_val (k := 4)
  · have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n) ≤ (3 : Fin n) := by
      intro hle
      rw [Fin.le_iff_val_le_val] at hle
      rw [val_three_eq (by omega)] at hle
      simp at hle
      omega
    rw [FinAux.val_sub_eq hnot]
    rw [val_three_eq (by omega)]
    simp
    omega
  · omega

/-- `cdist` is translation invariant. -/
lemma cdist_add_add (a i j : Fin n) : cdist (i + a) (j + a) = cdist i j := by
  unfold cdist
  have h1 : (i + a) - (j + a) = i - j := by abel_nf
  have h2 : (j + a) - (i + a) = j - i := by abel_nf
  rw [h1, h2]

/-- `cdist` is invariant under negation. -/
lemma cdist_neg_neg (i j : Fin n) : cdist (-i) (-j) = cdist i j := by
  unfold cdist
  have h1 : (-i) - (-j) = j - i := by abel_nf
  have h2 : (-j) - (-i) = i - j := by abel_nf
  rw [h1, h2, min_comm]

/-- `cdist i (i+3) = 3`. -/
lemma cdist_add_three_self (hn : 7 ≤ n) (i : Fin n) : cdist i (i + 3) = 3 := by
  have h := cdist_add_add (a := i) (i := (0 : Fin n)) (j := (3 : Fin n))
  rw [zero_add, add_comm (3 : Fin n) i] at h
  rw [h, cdist_zero_three (by omega)]

/-- `cdist (i+1) (i+3) = 2`. -/
lemma cdist_add_one_add_three (hn : 6 ≤ n) (i : Fin n) : cdist (i + 1) (i + 3) = 2 := by
  have h := cdist_add_add (a := i) (i := (1 : Fin n)) (j := (3 : Fin n))
  rw [add_comm (1 : Fin n) i, add_comm (3 : Fin n) i] at h
  rw [h, cdist_one_three (by omega)]

/-- `cdist (i-1) (i+3) = 4`. -/
lemma cdist_sub_one_add_three (hn : 8 ≤ n) (i : Fin n) : cdist (i - 1) (i + 3) = 4 := by
  have h := cdist_add_add (a := i) (i := (-1 : Fin n)) (j := (3 : Fin n))
  have e1 : (-1 : Fin n) + i = i - 1 := by abel_nf
  have e2 : (3 : Fin n) + i = i + 3 := by abel_nf
  rw [e1, e2] at h
  rw [h, ← last_eq_neg_one (by omega), cdist_last_three (by omega)]

/-! ## The complementary prism of a cycle -/

/-- The complementary prism of the cycle graph on `Fin n`. -/
abbrev CP (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) := compPrism (cycleGraph n)

lemma CP_adj_ll {i j : Fin n} :
    (CP n).Adj (Sum.inl i) (Sum.inl j) ↔ (cycleGraph n).Adj i j := Iff.rfl

lemma CP_adj_lr {i j : Fin n} : (CP n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := Iff.rfl

lemma CP_adj_rl {i j : Fin n} : (CP n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := Iff.rfl

lemma CP_adj_rr {i j : Fin n} :
    (CP n).Adj (Sum.inr i) (Sum.inr j) ↔ (cycleGraph n)ᶜ.Adj i j := Iff.rfl

section DistTable

set_option maxHeartbeats 1000000 in
lemma CP_edist_ll (hn8 : 8 ≤ n) (i j : Fin n) :
    (CP n).edist (Sum.inl i) (Sum.inl j) =
      if i = j then 0 else if cdist i j = 1 then 1 else if cdist i j = 2 then 2 else 3 := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij]
    by_cases h1 : cdist i j = 1
    · rw [if_pos h1]
      exact SimpleGraph.edist_eq_one_iff_adj.2 (CP_adj_ll.2 ((cdist_eq_one_iff i j).1 h1))
    · rw [if_neg h1]
      by_cases h2 : cdist i j = 2
      · rw [if_pos h2]
        refine le_antisymm ?_ ?_
        · obtain ⟨k, hik, hkj⟩ := exists_common_neighbor_of_cdist_two (by omega) h2
          exact edist_le_two (H := CP n) (CP_adj_ll.2 hik) (CP_adj_ll.2 hkj)
        · refine two_le_edist (by simp [hij]) ?_
          intro hadj
          exact h1 ((cdist_eq_one_iff i j).2 (CP_adj_ll.1 hadj))
      · rw [if_neg h2]
        have hne : i ≠ j := hij
        have hnotadj : ¬ (cycleGraph n).Adj i j := by
          intro hadj
          exact h1 ((cdist_eq_one_iff i j).2 hadj)
        have hr : (cycleGraph n)ᶜ.Adj i j := (compl_adj (cycleGraph n) i j).2 ⟨hne, hnotadj⟩
        refine le_antisymm ?_ ?_
        · exact edist_le_three (H := CP n) (CP_adj_lr.2 rfl) (CP_adj_rr.2 hr) (CP_adj_rl.2 rfl)
        · have h0 : cdist i j ≠ 0 := by
            intro h
            exact hij ((cdist_eq_zero_iff i j).1 h)
          rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
          apply Order.add_one_le_of_lt
          rw [SimpleGraph.two_lt_edist_iff]
          refine ⟨by simp [hij], ?_, ?_⟩
          · intro hadj
            exact h1 ((cdist_eq_one_iff i j).2 (CP_adj_ll.1 hadj))
          · rw [← Set.not_nonempty_iff_eq_empty]
            rintro ⟨w, hw⟩
            rw [SimpleGraph.mem_commonNeighbors] at hw
            obtain ⟨hwi, hwj⟩ := hw
            cases w with
            | inl k =>
              have hle := cdist_le_two_of_adj_adj (by omega) (CP_adj_ll.1 hwi) (CP_adj_ll.1 hwj)
              omega
            | inr k =>
              rw [CP_adj_lr] at hwi hwj
              exact hij (hwi.trans hwj.symm)

set_option maxHeartbeats 1000000 in
lemma CP_edist_lr (hn8 : 8 ≤ n) (i j : Fin n) :
    (CP n).edist (Sum.inl i) (Sum.inr j) = if i = j then 1 else 2 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact SimpleGraph.edist_eq_one_iff_adj.2 (CP_adj_lr.2 rfl)
  · rw [if_neg hij]
    refine le_antisymm ?_ ?_
    · by_cases h1 : cdist i j = 1
      · exact edist_le_two (H := CP n) (CP_adj_ll.2 ((cdist_eq_one_iff i j).1 h1)) (CP_adj_lr.2 rfl)
      · have h0 : 0 < cdist i j := cdist_pos hij
        have h2 : 2 ≤ cdist i j := by omega
        exact edist_le_two (H := CP n) (CP_adj_lr.2 rfl) (CP_adj_rr.2 (compl_adj_cdist.2 h2))
    · exact two_le_edist (by simp [hij]) (by rw [CP_adj_lr]; exact hij)

lemma CP_edist_rl (hn8 : 8 ≤ n) (i j : Fin n) :
    (CP n).edist (Sum.inr i) (Sum.inl j) = if i = j then 1 else 2 := by
  rw [SimpleGraph.edist_comm, CP_edist_lr hn8]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hh => h hh.symm)]

set_option maxHeartbeats 1000000 in
lemma CP_edist_rr (hn8 : 8 ≤ n) (i j : Fin n) :
    (CP n).edist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else if cdist i j = 1 then 2 else 1 := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij]
    by_cases h1 : cdist i j = 1
    · rw [if_pos h1]
      refine le_antisymm ?_ ?_
      · have hadj : (cycleGraph n).Adj i j := (cdist_eq_one_iff i j).1 h1
        rw [cycleGraph_adj'] at hadj
        have hk1 : 2 ≤ cdist i (i + 3) := by
          have h3 := cdist_add_three_self (n := n) (by omega : 7 ≤ n) (i := i)
          rw [h3]
          norm_num
        have hk2 : 2 ≤ cdist j (i + 3) := by
          rcases hadj with hadj | hadj
          · -- (i - j).val = 1
            have hadj' : i - j = 1 := by
              apply Fin.ext
              rw [hadj, val_one_eq (by omega)]
            have hi : i = 1 + j := (sub_eq_iff_eq_add).1 hadj'
            have hji : j = i - 1 := by
              rw [eq_sub_iff_add_eq]
              rw [hi, add_comm]
            subst hji
            have hsub := cdist_sub_one_add_three (n := n) (by omega : 8 ≤ n) (i := i)
            rw [hsub]
            norm_num
          · -- (j - i).val = 1
            have hadj' : j - i = 1 := by
              apply Fin.ext
              rw [hadj, val_one_eq (by omega)]
            have hji : j = i + 1 := by
              have h' := (sub_eq_iff_eq_add).1 hadj'
              rw [add_comm] at h'
              exact h'
            subst hji
            have hadd := cdist_add_one_add_three (n := n) (by omega : 6 ≤ n) (i := i)
            rw [hadd]
        exact edist_le_two (H := CP n) (CP_adj_rr.2 (compl_adj_cdist.2 hk1))
          (CP_adj_rr.2 (compl_adj_cdist.2 (by rw [cdist_comm]; exact hk2)))
      · refine two_le_edist (by simp [hij]) ?_
        intro hadj
        have hc : 2 ≤ cdist i j := compl_adj_cdist.1 (CP_adj_rr.1 hadj)
        omega
    · rw [if_neg h1]
      have hne : i ≠ j := hij
      have hnotadj : ¬ (cycleGraph n).Adj i j := by
        intro hadj
        exact h1 ((cdist_eq_one_iff i j).2 hadj)
      have h2 : 2 ≤ cdist i j := by
        have h0 : 0 < cdist i j := cdist_pos hij
        omega
      exact SimpleGraph.edist_eq_one_iff_adj.2 (CP_adj_rr.2 (compl_adj_cdist.2 h2))

end DistTable


end Dangalchev2026


namespace Dangalchev2026
open SimpleGraph

variable {n : ℕ} [NeZero n]

/-- Distance is preserved by a graph isomorphism. -/
lemma edist_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u v : V) :
    G.edist u v = H.edist (e u) (e v) := by
  have hhom : ∀ {a b : V}, G.Adj a b → H.Adj (e a) (e b) :=
    fun {a b} hab => e.map_adj_iff.2 hab
  have hhom' : ∀ {a b : W}, H.Adj a b → G.Adj (e.symm a) (e.symm b) :=
    fun {a b} hab => e.symm.map_adj_iff.2 hab
  have key1 : G.Reachable u v ↔ H.Reachable (e u) (e v) := by
    constructor
    · rintro ⟨p⟩
      exact ⟨p.map ⟨e, hhom⟩⟩
    · rintro ⟨p⟩
      exact ⟨by simpa using p.map ⟨e.symm, hhom'⟩⟩
  refine le_antisymm ?_ ?_
  · by_cases hr : H.edist (e u) (e v) = ⊤
    · have : G.edist u v = ⊤ := by
        rw [SimpleGraph.edist_eq_top_of_not_reachable]
        intro hG
        exact (SimpleGraph.edist_ne_top_iff_reachable.2 (key1.1 hG)) hr
      simp [this, hr]
    · obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top hr
      rw [← hp]
      have := G.edist_le (p.map ⟨e.symm, hhom'⟩)
      simpa using this
  · by_cases hr : G.edist u v = ⊤
    · have : H.edist (e u) (e v) = ⊤ := by
        rw [SimpleGraph.edist_eq_top_of_not_reachable]
        intro hH
        exact (SimpleGraph.edist_ne_top_iff_reachable.2 (key1.2 hH)) hr
      simp [this, hr]
    · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hr
      rw [← hp]
      have := H.edist_le (p.map ⟨e, hhom⟩)
      simpa using this

/-- Closeness is invariant under graph isomorphism. -/
lemma closeness_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    closeness G = closeness H := by
  have hrow : ∀ i : V, ∑ j ∈ Finset.univ.erase i, weight (G.edist i j) =
      ∑ j ∈ Finset.univ.erase (e i), weight (H.edist (e i) j) := by
    intro i
    have hmap : (Finset.univ.erase i).map e.toEquiv.toEmbedding = Finset.univ.erase (e i) := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨fun h => hy.1 (e.injective h), Finset.mem_univ _⟩
      · intro hx
        rw [Finset.mem_erase] at hx
        rw [Finset.mem_map]
        refine ⟨e.symm x, ?_, by simp⟩
        rw [Finset.mem_erase]
        exact ⟨fun h => hx.1 (by simpa using congrArg (⇑e) h), Finset.mem_univ _⟩
    rw [← hmap, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact edist_of_iso e i j
  simp only [closeness]
  rw [← Equiv.sum_comp e.toEquiv (fun i => ∑ j ∈ Finset.univ.erase i, weight (H.edist i j))]
  exact Finset.sum_congr rfl fun i _ => hrow i

/-- `CP n` with the matching edge `inl 0 — inr 0` deleted. -/
abbrev CG (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) :=
  (CP n).deleteEdges {s(Sum.inl 0, Sum.inr 0)}

/-! ### Cyclic distance to zero and to shifted indices -/

lemma min_eq_iff_of_pos {a b k : ℕ} :
    min a b = k ↔ (a = k ∧ k ≤ b) ∨ (b = k ∧ k ≤ a) := by
  constructor
  · intro h
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab] at h
      left; exact ⟨h, by omega⟩
    · rw [min_eq_right hab] at h
      right; exact ⟨h, by omega⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · rw [min_eq_left (by omega)]
      exact ha
    · rw [min_eq_right (by omega)]
      exact hb

lemma val_neg_one (hn : 2 ≤ n) : ((-1 : Fin n)).val = n - 1 := by
  rw [Fin.val_neg]
  rw [if_neg (by
    intro h
    have h' := congrArg Fin.val h
    rw [val_one_eq hn, Fin.val_zero] at h'
    omega)]
  rw [val_one_eq hn]

lemma val_neg_two (hn : 3 ≤ n) : ((-2 : Fin n)).val = n - 2 := by
  rw [Fin.val_neg]
  rw [if_neg (by
    intro h
    have h' := congrArg Fin.val h
    rw [val_two_eq hn, Fin.val_zero] at h'
    omega)]
  rw [val_two_eq hn]

lemma val_neg_three (hn : 4 ≤ n) : ((-3 : Fin n)).val = n - 3 := by
  rw [Fin.val_neg]
  rw [if_neg (by
    intro h
    have h' := congrArg Fin.val h
    rw [val_three_eq hn, Fin.val_zero] at h'
    omega)]
  rw [val_three_eq hn]

lemma cdist_zero_eq_one_iff (hn : 3 ≤ n) (j : Fin n) :
    cdist (0 : Fin n) j = 1 ↔ j = 1 ∨ j = -1 := by
  rw [cdist_zero]
  have hm : min j.val (n - j.val) = 1 ↔
      (j.val = 1 ∧ 1 ≤ n - j.val) ∨ (n - j.val = 1 ∧ 1 ≤ j.val) := min_eq_iff_of_pos
  rw [hm]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact Fin.ext (by rw [h1, val_one_eq (by omega)])
    · right; apply Fin.ext; rw [val_neg_one (by omega)]; omega
  · rintro (rfl | rfl)
    · exact Or.inl ⟨by rw [val_one_eq (by omega)], by rw [val_one_eq (by omega)]; omega⟩
    · exact Or.inr ⟨by rw [val_neg_one (by omega)]; omega, by rw [val_neg_one (by omega)]; omega⟩

lemma cdist_zero_eq_two_iff (hn : 4 ≤ n) (j : Fin n) :
    cdist (0 : Fin n) j = 2 ↔ j = 2 ∨ j = -2 := by
  rw [cdist_zero]
  have hm : min j.val (n - j.val) = 2 ↔
      (j.val = 2 ∧ 2 ≤ n - j.val) ∨ (n - j.val = 2 ∧ 2 ≤ j.val) := min_eq_iff_of_pos
  rw [hm]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact Fin.ext (by rw [h1, val_two_eq (by omega)])
    · right; apply Fin.ext; rw [val_neg_two (by omega)]; omega
  · rintro (rfl | rfl)
    · exact Or.inl ⟨by rw [val_two_eq (by omega)], by rw [val_two_eq (by omega)]; omega⟩
    · exact Or.inr ⟨by rw [val_neg_two (by omega)]; omega, by rw [val_neg_two (by omega)]; omega⟩

lemma cdist_zero_eq_three_iff (hn : 6 ≤ n) (j : Fin n) :
    cdist (0 : Fin n) j = 3 ↔ j = 3 ∨ j = -3 := by
  rw [cdist_zero]
  have hm : min j.val (n - j.val) = 3 ↔
      (j.val = 3 ∧ 3 ≤ n - j.val) ∨ (n - j.val = 3 ∧ 3 ≤ j.val) := min_eq_iff_of_pos
  rw [hm]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact Fin.ext (by rw [h1, val_three_eq (by omega)])
    · right; apply Fin.ext; rw [val_neg_three (by omega)]; omega
  · rintro (rfl | rfl)
    · exact Or.inl ⟨by rw [val_three_eq (by omega)], by rw [val_three_eq (by omega)]; omega⟩
    · exact Or.inr ⟨by rw [val_neg_three (by omega)]; omega, by rw [val_neg_three (by omega)]; omega⟩

lemma cdist_zero_le_three_iff (hn : 6 ≤ n) (j : Fin n) :
    cdist (0 : Fin n) j ≤ 3 ↔
      j = 0 ∨ j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2 ∨ j = 3 ∨ j = -3 := by
  constructor
  · intro h
    have h' : cdist (0 : Fin n) j = 0 ∨ cdist (0 : Fin n) j = 1 ∨
        cdist (0 : Fin n) j = 2 ∨ cdist (0 : Fin n) j = 3 := by omega
    rcases h' with h0 | h1 | h2 | h3
    · left; exact ((cdist_eq_zero_iff 0 j).1 h0).symm
    · rcases (cdist_zero_eq_one_iff (by omega) j).1 h1 with h | h
      · right; left; exact h
      · right; right; left; exact h
    · rcases (cdist_zero_eq_two_iff (by omega) j).1 h2 with h | h
      · right; right; right; left; exact h
      · right; right; right; right; left; exact h
    · rcases (cdist_zero_eq_three_iff hn j).1 h3 with h | h
      · right; right; right; right; right; left; exact h
      · right; right; right; right; right; right; exact h
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [cdist_self]; omega
    · have := (cdist_zero_eq_one_iff (by omega) (1 : Fin n)).2 (Or.inl rfl); omega
    · have := (cdist_zero_eq_one_iff (by omega) (-1 : Fin n)).2 (Or.inr rfl); omega
    · have := (cdist_zero_eq_two_iff (by omega) (2 : Fin n)).2 (Or.inl rfl); omega
    · have := (cdist_zero_eq_two_iff (by omega) (-2 : Fin n)).2 (Or.inr rfl); omega
    · have := (cdist_zero_eq_three_iff hn (3 : Fin n)).2 (Or.inl rfl); omega
    · have := (cdist_zero_eq_three_iff hn (-3 : Fin n)).2 (Or.inr rfl); omega

lemma cdist_zero_le_two_iff (hn : 4 ≤ n) (j : Fin n) :
    cdist (0 : Fin n) j ≤ 2 ↔
      j = 0 ∨ j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2 := by
  constructor
  · intro h
    have h' : cdist (0 : Fin n) j = 0 ∨ cdist (0 : Fin n) j = 1 ∨ cdist (0 : Fin n) j = 2 := by
      omega
    rcases h' with h0 | h1 | h2
    · left; exact ((cdist_eq_zero_iff 0 j).1 h0).symm
    · rcases (cdist_zero_eq_one_iff (by omega) j).1 h1 with h | h
      · right; left; exact h
      · right; right; left; exact h
    · rcases (cdist_zero_eq_two_iff (by omega) j).1 h2 with h | h
      · right; right; right; left; exact h
      · right; right; right; right; exact h
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · rw [cdist_self]; omega
    · have := (cdist_zero_eq_one_iff (by omega) (1 : Fin n)).2 (Or.inl rfl); omega
    · have := (cdist_zero_eq_one_iff (by omega) (-1 : Fin n)).2 (Or.inr rfl); omega
    · have := (cdist_zero_eq_two_iff (by omega) (2 : Fin n)).2 (Or.inl rfl); omega
    · have := (cdist_zero_eq_two_iff (by omega) (-2 : Fin n)).2 (Or.inr rfl); omega

lemma cdist_eq_one_iff_shift (hn : 3 ≤ n) (a j : Fin n) :
    cdist a j = 1 ↔ j - a = 1 ∨ j - a = -1 := by
  have h := cdist_add_add (a := -a) (i := a) (j := j)
  simp only [add_neg_cancel, zero_add] at h
  have e : j + -a = j - a := by abel_nf
  rw [e] at h
  rw [← h, cdist_zero_eq_one_iff hn]

lemma cdist_eq_two_iff_shift (hn : 4 ≤ n) (a j : Fin n) :
    cdist a j = 2 ↔ j - a = 2 ∨ j - a = -2 := by
  have h := cdist_add_add (a := -a) (i := a) (j := j)
  simp only [add_neg_cancel, zero_add] at h
  have e : j + -a = j - a := by abel_nf
  rw [e] at h
  rw [← h, cdist_zero_eq_two_iff hn]

/-! ### Adjacency -/

lemma sym2_inl_inl_ne {i j : Fin n} :
    s(Sum.inl i, Sum.inl j) ≠ s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n)) := by
  simp

lemma sym2_inr_inr_ne {i j : Fin n} :
    s(Sum.inr i, Sum.inr j) ≠ s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n)) := by
  simp

lemma sym2_inl_inr_ne {i j : Fin n} (hi : i ≠ 0) :
    s(Sum.inl i, Sum.inr j) ≠ s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n)) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hi (Sum.inl.inj h1)
  · exact absurd h1 (by simp)

lemma sym2_inr_inl_ne {i j : Fin n} (hi : i ≠ 0) :
    s(Sum.inr i, Sum.inl j) ≠ s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n)) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1 (by simp)
  · exact hi (Sum.inr.inj h1)

lemma CG_adj_ll {i j : Fin n} :
    (CG n).Adj (Sum.inl i) (Sum.inl j) ↔ (cycleGraph n).Adj i j := by
  rw [CG, deleteEdges_adj, CP_adj_ll]
  exact ⟨fun h => h.1, fun h => ⟨h, sym2_inl_inl_ne⟩⟩

lemma CG_adj_lr {i j : Fin n} :
    (CG n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j ∧ i ≠ 0 := by
  rw [CG, deleteEdges_adj, CP_adj_lr]
  constructor
  · rintro ⟨hij, hne⟩
    refine ⟨hij, ?_⟩
    intro hi
    apply hne
    subst hi
    rw [hij]
    simp
  · rintro ⟨rfl, hi⟩
    refine ⟨rfl, ?_⟩
    rw [Set.mem_singleton_iff]
    exact sym2_inl_inr_ne hi

lemma CG_adj_rl {i j : Fin n} :
    (CG n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j ∧ i ≠ 0 := by
  rw [CG, deleteEdges_adj, CP_adj_rl]
  constructor
  · rintro ⟨hij, hne⟩
    refine ⟨hij, ?_⟩
    intro hi
    apply hne
    subst hi
    rw [hij]
    simp
  · rintro ⟨rfl, hi⟩
    refine ⟨rfl, ?_⟩
    rw [Set.mem_singleton_iff]
    exact sym2_inr_inl_ne hi

lemma CG_adj_rr {i j : Fin n} :
    (CG n).Adj (Sum.inr i) (Sum.inr j) ↔ (cycleGraph n)ᶜ.Adj i j := by
  rw [CG, deleteEdges_adj, CP_adj_rr]
  exact ⟨fun h => h.1, fun h => ⟨h, sym2_inr_inr_ne⟩⟩

/-- Cycle adjacency via cyclic distance. -/
lemma cycle_adj_iff_cdist_one (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ cdist i j = 1 := (cdist_eq_one_iff i j).symm

lemma CG_neighbors_l (hn : 4 ≤ n) (a : Fin n) (ha : a ≠ 0) {w : Fin n ⊕ Fin n} :
    (CG n).Adj (Sum.inl a) w ↔ w = Sum.inl (a + 1) ∨ w = Sum.inl (a - 1) ∨ w = Sum.inr a := by
  cases w with
  | inl j =>
    rw [CG_adj_ll, cycle_adj_iff_cdist_one, cdist_eq_one_iff_shift (by omega)]
    constructor
    · rintro (h | h)
      · left
        have h' : j = 1 + a := (sub_eq_iff_eq_add).1 h
        rw [h', add_comm]
      · right; left
        have h' : j = -1 + a := (sub_eq_iff_eq_add).1 h
        rw [h']
        congr 1
        abel_nf
    · rintro (h | h | h)
      · left
        have h' : j = a + 1 := Sum.inl.inj h
        rw [h']
        abel_nf
      · right
        have h' : j = a - 1 := Sum.inl.inj h
        rw [h']
        abel_nf
      · exact absurd h (by simp)
  | inr j =>
    rw [CG_adj_lr]
    constructor
    · rintro ⟨h, -⟩
      right; right; rw [← h]
    · rintro (h | h | h)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · refine ⟨?_, ha⟩
        exact (Sum.inr.inj h).symm

lemma CG_neighbors_l_zero (hn : 3 ≤ n) {w : Fin n ⊕ Fin n} :
    (CG n).Adj (Sum.inl (0 : Fin n)) w ↔ w = Sum.inl (1 : Fin n) ∨ w = Sum.inl (-1 : Fin n) := by
  cases w with
  | inl j =>
    rw [CG_adj_ll, cycle_adj_iff_cdist_one, cdist_eq_one_iff_shift hn]
    constructor
    · rintro (h | h)
      · left
        have h' : j = 1 + 0 := (sub_eq_iff_eq_add).1 h
        rw [h', add_zero]
      · right
        have h' : j = -1 + 0 := (sub_eq_iff_eq_add).1 h
        rw [h', add_zero]
    · rintro (h | h)
      · left
        have h' : j = 1 := Sum.inl.inj h
        rw [h']
        abel_nf
      · right
        have h' : j = -1 := Sum.inl.inj h
        rw [h']
        abel_nf
  | inr j =>
    rw [CG_adj_lr]
    constructor
    · rintro ⟨h, hne⟩
      exact absurd h (by simpa using hne)
    · intro h
      exact absurd h (by simp)

lemma CG_neighbors_r_zero {w : Fin n ⊕ Fin n} :
    (CG n).Adj (Sum.inr (0 : Fin n)) w ↔
      ∃ j : Fin n, w = Sum.inr j ∧ 2 ≤ cdist (0 : Fin n) j := by
  cases w with
  | inl j =>
    rw [CG_adj_rl]
    constructor
    · rintro ⟨h, hne⟩
      exact absurd rfl hne
    · rintro ⟨k, hk, -⟩
      simp at hk
  | inr j =>
    rw [CG_adj_rr, compl_adj_cdist]
    exact ⟨fun h => ⟨j, rfl, h⟩, by rintro ⟨k, hk, h⟩; rw [Sum.inr.inj hk]; exact h⟩

lemma CG_neighbors_r (a : Fin n) (ha : a ≠ 0) {w : Fin n ⊕ Fin n} :
    (CG n).Adj (Sum.inr a) w ↔
      w = Sum.inl a ∨ ∃ j : Fin n, w = Sum.inr j ∧ 2 ≤ cdist a j := by
  cases w with
  | inl j =>
    rw [CG_adj_rl]
    constructor
    · rintro ⟨h, -⟩
      left; rw [← h]
    · rintro (h | ⟨k, hk, -⟩)
      · refine ⟨?_, ha⟩
        exact (Sum.inl.inj h).symm
      · simp at hk
  | inr j =>
    rw [CG_adj_rr, compl_adj_cdist]
    exact ⟨fun h => Or.inr ⟨j, rfl, h⟩,
      by rintro (h | ⟨k, hk, h⟩)
         · exact absurd h (by simp)
         · rw [Sum.inr.inj hk]; exact h⟩

/-! ### Comparison of distances in `CG` and `CP` -/

lemma CP_edist_le_CG (x y : Fin n ⊕ Fin n) :
    (CP n).edist x y ≤ (CG n).edist x y :=
  edist_le_of_le (deleteEdges_le _) x y

lemma CP_edist_ll_two (hn : 8 ≤ n) {i j : Fin n} (h : cdist i j = 2) :
    (CP n).edist (Sum.inl i) (Sum.inl j) = 2 := by
  rw [CP_edist_ll hn]
  rw [if_neg (by intro hij; subst hij; simp [cdist_self] at h),
    if_neg (by omega : cdist i j ≠ 1), if_pos h]

lemma CP_edist_ll_three (hn : 8 ≤ n) {i j : Fin n} (h : 3 ≤ cdist i j) :
    (CP n).edist (Sum.inl i) (Sum.inl j) = 3 := by
  rw [CP_edist_ll hn]
  rw [if_neg (by intro hij; subst hij; simp [cdist_self] at h),
    if_neg (by omega : cdist i j ≠ 1), if_neg (by omega : cdist i j ≠ 2)]

lemma CP_edist_lr_two (hn : 8 ≤ n) {i j : Fin n} (h : i ≠ j) :
    (CP n).edist (Sum.inl i) (Sum.inr j) = 2 := by
  rw [CP_edist_lr hn, if_neg h]

lemma CP_edist_ll_one (hn : 8 ≤ n) {i j : Fin n} (h : cdist i j = 1) :
    (CP n).edist (Sum.inl i) (Sum.inl j) = 1 := by
  rw [CP_edist_ll hn]
  rw [if_neg (by intro hij; subst hij; simp [cdist_self] at h), if_pos h]

lemma CP_edist_rr_two (hn : 8 ≤ n) {i j : Fin n} (h : cdist i j = 1) :
    (CP n).edist (Sum.inr i) (Sum.inr j) = 2 := by
  rw [CP_edist_rr hn, if_neg (by intro hij; subst hij; simp [cdist_self] at h)]
  rw [if_pos h]

lemma CP_edist_rr_one (hn : 8 ≤ n) {i j : Fin n} (h : 2 ≤ cdist i j) :
    (CP n).edist (Sum.inr i) (Sum.inr j) = 1 := by
  rw [CP_edist_rr hn]
  rw [if_neg (by intro hij; subst hij; simp [cdist_self] at h)]
  rw [if_neg (by omega : cdist i j ≠ 1)]

/-! ### Distances in `CG` on the changed pairs -/

lemma CG_edist_ll_two (hn : 8 ≤ n) {i j : Fin n} (h : cdist i j = 2) :
    (CG n).edist (Sum.inl i) (Sum.inl j) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hik, hkj⟩ := exists_common_neighbor_of_cdist_two hn h
    exact edist_le_two (CG_adj_ll.2 hik) (CG_adj_ll.2 hkj)
  · rw [← CP_edist_ll_two (by omega) h]
    exact CP_edist_le_CG _ _

lemma CG_edist_ll_three_nonzero (hn : 8 ≤ n) {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0)
    (h : 3 ≤ cdist i j) :
    (CG n).edist (Sum.inl i) (Sum.inl j) = 3 := by
  refine le_antisymm ?_ ?_
  · have hr : (cycleGraph n)ᶜ.Adj i j := compl_adj_cdist.2 (by omega)
    exact edist_le_three (CG_adj_lr.2 ⟨rfl, hi⟩) (CG_adj_rr.2 hr) (CG_adj_rl.2 ⟨rfl, hj⟩)
  · rw [← CP_edist_ll_three (by omega) h]
    exact CP_edist_le_CG _ _

lemma one_ne_zero_fin (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_one_eq hn, Fin.val_zero] at h'
  omega

lemma two_ne_zero_fin (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_two_eq hn, Fin.val_zero] at h'
  omega

lemma neg_one_ne_zero_fin (hn : 2 ≤ n) : (-1 : Fin n) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_neg_one hn, Fin.val_zero] at h'
  omega

lemma neg_two_ne_zero_fin (hn : 3 ≤ n) : (-2 : Fin n) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_neg_two hn, Fin.val_zero] at h'
  omega

lemma CG_adj_l0_l1 (hn : 8 ≤ n) : (CG n).Adj (Sum.inl (0 : Fin n)) (Sum.inl (1 : Fin n)) :=
  (CG_neighbors_l_zero (by omega)).2 (Or.inl rfl)

lemma CG_adj_l0_lneg1 (hn : 8 ≤ n) : (CG n).Adj (Sum.inl (0 : Fin n)) (Sum.inl (-1 : Fin n)) :=
  (CG_neighbors_l_zero (by omega)).2 (Or.inr rfl)

lemma CG_adj_l1_l2 (hn : 8 ≤ n) : (CG n).Adj (Sum.inl (1 : Fin n)) (Sum.inl (2 : Fin n)) := by
  have h := (CG_neighbors_l (n := n) (by omega) (1 : Fin n) (one_ne_zero_fin (by omega))).2 (Or.inl rfl)
  simpa [one_add_one_eq (by omega : 3 ≤ n)] using h

lemma CG_adj_l2_l3 (hn : 8 ≤ n) : (CG n).Adj (Sum.inl (2 : Fin n)) (Sum.inl (3 : Fin n)) := by
  have h := (CG_neighbors_l (n := n) (by omega) (2 : Fin n) (two_ne_zero_fin (by omega))).2 (Or.inl rfl)
  simpa [two_add_one_eq (by omega : 4 ≤ n)] using h

lemma CG_adj_lneg1_lneg2 (hn : 8 ≤ n) :
    (CG n).Adj (Sum.inl (-1 : Fin n)) (Sum.inl (-2 : Fin n)) := by
  have h := (CG_neighbors_l (n := n) (by omega) (-1 : Fin n) (neg_one_ne_zero_fin (by omega))).2
    (Or.inr (Or.inl rfl))
  have e : (-1 : Fin n) - 1 = -2 := by
    apply Fin.ext
    rw [Fin.sub_val_of_le (le_of_val_le (by rw [val_one_eq (by omega), val_neg_one (by omega)]; omega))]
    rw [val_neg_one (by omega), val_one_eq (by omega), val_neg_two (by omega)]
    omega
  rw [e] at h
  exact h

lemma CG_adj_lneg2_lneg3 (hn : 8 ≤ n) :
    (CG n).Adj (Sum.inl (-2 : Fin n)) (Sum.inl (-3 : Fin n)) := by
  have h := (CG_neighbors_l (n := n) (by omega) (-2 : Fin n) (neg_two_ne_zero_fin (by omega))).2
    (Or.inr (Or.inl rfl))
  have e : (-2 : Fin n) - 1 = -3 := by
    apply Fin.ext
    rw [Fin.sub_val_of_le (le_of_val_le (by rw [val_one_eq (by omega), val_neg_two (by omega)]; omega))]
    rw [val_neg_two (by omega), val_one_eq (by omega), val_neg_three (by omega)]
    omega
  rw [e] at h
  exact h

lemma cdist_zero_pred_ge_three {j : Fin n} (h : 4 ≤ cdist (0 : Fin n) j) :
    3 ≤ cdist (0 : Fin n) (j - 1) := by
  rw [cdist_zero] at h ⊢
  have ha : 4 ≤ j.val := le_trans h (min_le_left _ _)
  have hb : 4 ≤ n - j.val := le_trans h (min_le_right _ _)
  have hj : j ≠ 0 := by
    intro hh; subst hh; simp at ha
  rw [Fin.val_sub_one_of_ne_zero hj]
  exact le_min (by omega) (by omega)

lemma cdist_zero_succ_ge_three {j : Fin n} (h : 4 ≤ cdist (0 : Fin n) j) :
    3 ≤ cdist (0 : Fin n) (j + 1) := by
  rw [cdist_zero] at h ⊢
  have ha : 4 ≤ j.val := le_trans h (min_le_left _ _)
  have hb : 4 ≤ n - j.val := le_trans h (min_le_right _ _)
  rw [Fin.val_add_eq_ite, val_one_eq (by omega)]
  have hlt : j.val + 1 < n := by omega
  rw [if_neg (by omega : ¬ n ≤ j.val + 1)]
  exact le_min (by omega) (by omega)

lemma CG_edist_ll_three_zero (hn : 8 ≤ n) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inl (3 : Fin n)) = 3 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_three (CG_adj_l0_l1 hn) (CG_adj_l1_l2 hn) (CG_adj_l2_l3 hn)
  · have hCP : (CP n).edist (Sum.inl (0 : Fin n)) (Sum.inl (3 : Fin n)) = 3 := by
      apply CP_edist_ll_three (by omega)
      rw [cdist_zero_three (by omega)]
    rw [← hCP]
    exact CP_edist_le_CG _ _

lemma CG_edist_ll_three_zero_neg (hn : 8 ≤ n) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inl (-3 : Fin n)) = 3 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_three (CG_adj_l0_lneg1 hn) (CG_adj_lneg1_lneg2 hn) (CG_adj_lneg2_lneg3 hn)
  · have hCP : (CP n).edist (Sum.inl (0 : Fin n)) (Sum.inl (-3 : Fin n)) = 3 := by
      apply CP_edist_ll_three (by omega)
      have h3 : cdist (0 : Fin n) (-3) = 3 :=
        (cdist_zero_eq_three_iff (by omega) (-3)).2 (Or.inr rfl)
      omega
    rw [← hCP]
    exact CP_edist_le_CG _ _

lemma three_lt_edist {W : Type*} {H : SimpleGraph W} {x y : W} (hne : x ≠ y)
    (h : ∀ w, H.Adj x w → 2 < H.edist w y) : 3 < H.edist x y := by
  by_contra hle
  rw [not_lt] at hle
  rcases edist_le_three_cases hle with rfl | hadj | ⟨w, h1, h2⟩ | ⟨w, z, h1, h2, h3⟩
  · exact hne rfl
  · have := h y hadj
    rw [edist_self] at this
    norm_num at this
  · have := h w h1
    rw [edist_eq_one_iff_adj.2 h2] at this
    norm_num at this
  · have hle2 : H.edist w y ≤ 2 := edist_le_two h2 h3
    exact absurd (h w h1) (not_lt_of_ge hle2)

/-- Lower bound `4 ≤ d(L0, Lj)` for far `j`. -/
lemma CG_edist_l0_lj_ge_four (hn : 8 ≤ n) {j : Fin n} (h : 4 ≤ cdist (0 : Fin n) j) :
    4 ≤ (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inl j) := by
  have hne : (Sum.inl (0 : Fin n) : Fin n ⊕ Fin n) ≠ (Sum.inl j) := by
    intro hh
    have h' := Sum.inl.inj hh
    subst h'
    simp [cdist_self] at h
  have key : 3 < (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inl j) := by
    apply three_lt_edist hne
    intro w hw
    rcases (CG_neighbors_l_zero (by omega)).1 hw with rfl | rfl
    · have hc : 3 ≤ cdist (1 : Fin n) j := by
        have h' : cdist (1 : Fin n) j = cdist (0 : Fin n) (j - 1) := by
          have hh := cdist_add_add (a := (-1 : Fin n)) (i := (1 : Fin n)) (j := j)
          have e0 : (1 : Fin n) + -1 = 0 := by abel_nf
          have e1 : j + -1 = j - 1 := by abel_nf
          rw [e0, e1] at hh
          exact hh.symm
        rw [h']
        exact cdist_zero_pred_ge_three h
      have hCP : (CP n).edist (Sum.inl (1 : Fin n)) (Sum.inl j) = 3 :=
        CP_edist_ll_three (by omega) hc
      have h2 : (2 : ℕ∞) < (CP n).edist (Sum.inl (1 : Fin n)) (Sum.inl j) := by
        rw [hCP]; norm_num
      exact lt_of_lt_of_le h2 (CP_edist_le_CG _ _)
    · have hc : 3 ≤ cdist (-1 : Fin n) j := by
        have h' : cdist (-1 : Fin n) j = cdist (0 : Fin n) (j + 1) := by
          have hh := cdist_add_add (a := (1 : Fin n)) (i := (-1 : Fin n)) (j := j)
          rw [neg_add_cancel] at hh
          exact hh.symm
        rw [h']
        exact cdist_zero_succ_ge_three h
      have hCP : (CP n).edist (Sum.inl (-1 : Fin n)) (Sum.inl j) = 3 :=
        CP_edist_ll_three (by omega) hc
      have h2 : (2 : ℕ∞) < (CP n).edist (Sum.inl (-1 : Fin n)) (Sum.inl j) := by
        rw [hCP]; norm_num
      exact lt_of_lt_of_le h2 (CP_edist_le_CG _ _)
  rw [show (4 : ℕ∞) = 3 + 1 by norm_num]
  exact Order.add_one_le_of_lt key

lemma cdist_zero_pred_ge_two {j : Fin n} (h : 3 ≤ cdist (0 : Fin n) j) :
    2 ≤ cdist (0 : Fin n) (j - 1) := by
  rw [cdist_zero] at h ⊢
  have ha : 3 ≤ j.val := le_trans h (min_le_left _ _)
  have hb : 3 ≤ n - j.val := le_trans h (min_le_right _ _)
  have hj : j ≠ 0 := by intro hh; subst hh; simp at ha
  rw [Fin.val_sub_one_of_ne_zero hj]
  exact le_min (by omega) (by omega)

lemma cdist_zero_succ_ge_two {j : Fin n} (h : 3 ≤ cdist (0 : Fin n) j) :
    2 ≤ cdist (0 : Fin n) (j + 1) := by
  rw [cdist_zero] at h ⊢
  have ha : 3 ≤ j.val := le_trans h (min_le_left _ _)
  have hb : 3 ≤ n - j.val := le_trans h (min_le_right _ _)
  rw [Fin.val_add_eq_ite, val_one_eq (by omega)]
  have hlt : j.val + 1 < n := by omega
  rw [if_neg (by omega : ¬ n ≤ j.val + 1)]
  exact le_min (by omega) (by omega)

lemma cdist_one_ge_two_of_zero_ge_three {j : Fin n} (h : 3 ≤ cdist (0 : Fin n) j) :
    2 ≤ cdist (1 : Fin n) j := by
  have h' : cdist (1 : Fin n) j = cdist (0 : Fin n) (j - 1) := by
    have hh := cdist_add_add (a := (-1 : Fin n)) (i := (1 : Fin n)) (j := j)
    have e0 : (1 : Fin n) + -1 = 0 := by abel_nf
    have e1 : j + -1 = j - 1 := by abel_nf
    rw [e0, e1] at hh
    exact hh.symm
  rw [h']
  exact cdist_zero_pred_ge_two h

lemma cdist_zero_ge_three_of_ge_four {j : Fin n} (h : 4 ≤ cdist (0 : Fin n) j) :
    3 ≤ cdist (0 : Fin n) (j + 1) := cdist_zero_succ_ge_three h

lemma cdist_lr_adj_of {i j : Fin n} (h : cdist i j = 1) :
    (CG n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  rw [CG_adj_lr]
  constructor
  · exact fun hh => hh.1
  · intro hij
    refine ⟨hij, ?_⟩
    intro hi
    subst hi
    rw [← hij] at h
    simp [cdist_self] at h

lemma cdist_zero_two_c : cdist (2 : Fin n) (0 : Fin n) = cdist (0 : Fin n) (2 : Fin n) :=
  cdist_comm _ _

lemma cdist_zero_neg_two_c : cdist (-2 : Fin n) (0 : Fin n) = cdist (0 : Fin n) (-2 : Fin n) :=
  cdist_comm _ _

lemma two_le_cdist_two_zero (hn : 4 ≤ n) : 2 ≤ cdist (2 : Fin n) (0 : Fin n) := by
  rw [cdist_zero_two_c]
  exact le_of_eq ((cdist_zero_eq_two_iff hn 2).2 (Or.inl rfl)).symm

lemma two_le_cdist_neg_two_zero (hn : 4 ≤ n) : 2 ≤ cdist (-2 : Fin n) (0 : Fin n) := by
  rw [cdist_zero_neg_two_c]
  exact le_of_eq ((cdist_zero_eq_two_iff hn (-2)).2 (Or.inr rfl)).symm

lemma CG_edist_l1_r0 (hn : 8 ≤ n) :
    (CG n).edist (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n)) = 3 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_three (CG_adj_l1_l2 hn)
      (CG_adj_lr.2 ⟨rfl, two_ne_zero_fin (by omega)⟩)
      (CG_adj_rr.2 (compl_adj_cdist.2 (two_le_cdist_two_zero (by omega))))
  · have hne : (Sum.inl (1 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inr (0 : Fin n) := by simp
    have hna : ¬ (CG n).Adj (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n)) := by
      rw [CG_adj_lr]; simp
    have hempty : (CG n).commonNeighbors (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [SimpleGraph.mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      cases w with
      | inl j =>
        rw [CG_adj_rl] at h2
        exact absurd rfl h2.2
      | inr j =>
        rw [CG_adj_lr] at h1
        have hj : j = 1 := h1.1.symm
        subst hj
        rw [CG_neighbors_r_zero] at h2
        obtain ⟨k, hk, hc⟩ := h2
        have hk1 : (1 : Fin n) = k := Sum.inr.inj hk
        rw [← hk1] at hc
        have h01 : cdist (0 : Fin n) (1 : Fin n) = 1 :=
          (cdist_zero_eq_one_iff (by omega) (1 : Fin n)).2 (Or.inl rfl)
        omega
    have hlt : 2 < (CG n).edist (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n)) :=
      SimpleGraph.two_lt_edist_iff.2 ⟨hne, hna, hempty⟩
    rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
    exact Order.add_one_le_of_lt hlt

lemma CG_edist_lneg1_r0 (hn : 8 ≤ n) :
    (CG n).edist (Sum.inl (-1 : Fin n)) (Sum.inr (0 : Fin n)) = 3 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_three (CG_adj_lneg1_lneg2 hn)
      (CG_adj_lr.2 ⟨rfl, neg_two_ne_zero_fin (by omega)⟩)
      (CG_adj_rr.2 (compl_adj_cdist.2 (two_le_cdist_neg_two_zero (by omega))))
  · have hne : (Sum.inl (-1 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inr (0 : Fin n) := by simp
    have hna : ¬ (CG n).Adj (Sum.inl (-1 : Fin n)) (Sum.inr (0 : Fin n)) := by
      rw [CG_adj_lr]; simp
    have hempty : (CG n).commonNeighbors (Sum.inl (-1 : Fin n)) (Sum.inr (0 : Fin n)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [SimpleGraph.mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      cases w with
      | inl j =>
        rw [CG_adj_rl] at h2
        exact absurd rfl h2.2
      | inr j =>
        rw [CG_adj_lr] at h1
        have hj : j = -1 := h1.1.symm
        subst hj
        rw [CG_neighbors_r_zero] at h2
        obtain ⟨k, hk, hc⟩ := h2
        have hk1 : (-1 : Fin n) = k := Sum.inr.inj hk
        rw [← hk1] at hc
        have h01 : cdist (0 : Fin n) (-1 : Fin n) = 1 :=
          (cdist_zero_eq_one_iff (by omega) (-1 : Fin n)).2 (Or.inr rfl)
        omega
    have hlt : 2 < (CG n).edist (Sum.inl (-1 : Fin n)) (Sum.inr (0 : Fin n)) :=
      SimpleGraph.two_lt_edist_iff.2 ⟨hne, hna, hempty⟩
    rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
    exact Order.add_one_le_of_lt hlt

lemma CG_edist_l0_r0 (hn : 8 ≤ n) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inr (0 : Fin n)) = 4 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_four (CG_adj_l0_l1 hn) (CG_adj_l1_l2 hn)
      (CG_adj_lr.2 ⟨rfl, two_ne_zero_fin (by omega)⟩)
      (CG_adj_rr.2 (compl_adj_cdist.2 (two_le_cdist_two_zero (by omega))))
  · have hlt : 3 < (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inr (0 : Fin n)) := by
      apply three_lt_edist (by simp)
      intro w hw
      rcases (CG_neighbors_l_zero (by omega)).1 hw with rfl | rfl
      · have h3 : (CG n).edist (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n)) = 3 :=
          CG_edist_l1_r0 hn
        rw [h3]; norm_num
      · have h3 : (CG n).edist (Sum.inl (-1 : Fin n)) (Sum.inr (0 : Fin n)) = 3 :=
          CG_edist_lneg1_r0 hn
        rw [h3]; norm_num
    rw [show (4 : ℕ∞) = 3 + 1 by norm_num]
    exact Order.add_one_le_of_lt hlt

lemma cdist_one_ge_three_of_zero_ge_four {j : Fin n} (h : 4 ≤ cdist (0 : Fin n) j) :
    3 ≤ cdist (1 : Fin n) j := by
  have h' : cdist (1 : Fin n) j = cdist (0 : Fin n) (j - 1) := by
    have hh := cdist_add_add (a := (-1 : Fin n)) (i := (1 : Fin n)) (j := j)
    have e0 : (1 : Fin n) + -1 = 0 := by abel_nf
    have e1 : j + -1 = j - 1 := by abel_nf
    rw [e0, e1] at hh
    exact hh.symm
  rw [h']
  exact cdist_zero_pred_ge_three h

lemma CG_edist_l0_r1 (hn : 8 ≤ n) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inr (1 : Fin n)) = 2 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_two (CG_adj_l0_l1 hn) (CG_adj_lr.2 ⟨rfl, one_ne_zero_fin (by omega)⟩)
  · exact two_le_edist (by simp) (by rw [CG_adj_lr]; simp)

lemma CG_edist_l0_rneg1 (hn : 8 ≤ n) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inr (-1 : Fin n)) = 2 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_two (CG_adj_l0_lneg1 hn) (CG_adj_lr.2 ⟨rfl, neg_one_ne_zero_fin (by omega)⟩)
  · exact two_le_edist (by simp) (by rw [CG_adj_lr]; simp)

lemma CG_edist_l0_rj_far (hn : 8 ≤ n) {j : Fin n} (h : 2 ≤ cdist (0 : Fin n) j) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inr j) = 3 := by
  have hj0 : j ≠ 0 := by
    intro hh; subst hh; simp [cdist_self] at h
  have hj1 : j ≠ 1 := by
    intro hh; subst hh
    have : cdist (0 : Fin n) 1 = 1 := (cdist_zero_eq_one_iff (by omega) (1 : Fin n)).2 (Or.inl rfl)
    omega
  have hjm1 : j ≠ -1 := by
    intro hh; subst hh
    have : cdist (0 : Fin n) (-1) = 1 := (cdist_zero_eq_one_iff (by omega) (-1 : Fin n)).2 (Or.inr rfl)
    omega
  refine le_antisymm ?_ ?_
  · by_cases hj2 : j = 2
    · subst hj2
      exact edist_le_three (CG_adj_l0_l1 hn) (CG_adj_l1_l2 hn)
        (CG_adj_lr.2 ⟨rfl, two_ne_zero_fin (by omega)⟩)
    · by_cases hjm2 : j = -2
      · subst hjm2
        exact edist_le_three (CG_adj_l0_lneg1 hn) (CG_adj_lneg1_lneg2 hn)
          (CG_adj_lr.2 ⟨rfl, neg_two_ne_zero_fin (by omega)⟩)
      · have h3 : 3 ≤ cdist (0 : Fin n) j := by
          have h0 : cdist (0 : Fin n) j ≠ 0 := by
            intro hh; exact hj0 ((cdist_eq_zero_iff 0 j).1 hh).symm
          have h1 : cdist (0 : Fin n) j ≠ 1 := by
            intro hh
            rcases (cdist_zero_eq_one_iff (by omega) j).1 hh with h' | h'
            · exact hj1 h'
            · exact hjm1 h'
          have h2 : cdist (0 : Fin n) j ≠ 2 := by
            intro hh
            rcases (cdist_zero_eq_two_iff (by omega) j).1 hh with h' | h'
            · exact hj2 h'
            · exact hjm2 h'
          omega
        have h12 : 2 ≤ cdist (1 : Fin n) j := cdist_one_ge_two_of_zero_ge_three h3
        exact edist_le_three (CG_adj_l0_l1 hn)
          (CG_adj_lr.2 ⟨rfl, one_ne_zero_fin (by omega)⟩)
          (CG_adj_rr.2 (compl_adj_cdist.2 h12))
  · have hne : (Sum.inl (0 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp
    have hna : ¬ (CG n).Adj (Sum.inl (0 : Fin n)) (Sum.inr j) := by
      rw [CG_adj_lr]; simp
    have hempty : (CG n).commonNeighbors (Sum.inl (0 : Fin n)) (Sum.inr j) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [SimpleGraph.mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      cases w with
      | inl k =>
        rw [CG_neighbors_l_zero (by omega)] at h1
        rcases h1 with h1 | h1
        · rw [h1] at h2
          rw [CG_adj_rl] at h2
          have hk : j = 1 := h2.1
          subst hk
          have hc := (cdist_zero_eq_one_iff (by omega) (1 : Fin n)).2 (Or.inl rfl)
          omega
        · rw [h1] at h2
          rw [CG_adj_rl] at h2
          have hk : j = -1 := h2.1
          subst hk
          have hc := (cdist_zero_eq_one_iff (by omega) (-1 : Fin n)).2 (Or.inr rfl)
          omega
      | inr k =>
        rw [CG_adj_lr] at h1
        exact h1.2 rfl
    have hlt : 2 < (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inr j) :=
      SimpleGraph.two_lt_edist_iff.2 ⟨hne, hna, hempty⟩
    rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
    exact Order.add_one_le_of_lt hlt

lemma CG_edist_l0_lj_four (hn : 8 ≤ n) {j : Fin n} (h : 4 ≤ cdist (0 : Fin n) j) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inl j) = 4 := by
  refine le_antisymm ?_ ?_
  · have h13 : 3 ≤ cdist (1 : Fin n) j := cdist_one_ge_three_of_zero_ge_four h
    have h12 : 2 ≤ cdist (1 : Fin n) j := by omega
    have hj0 : j ≠ 0 := by
      intro hh; subst hh; simp [cdist_self] at h
    exact edist_le_four (CG_adj_l0_l1 hn)
      (CG_adj_lr.2 ⟨rfl, one_ne_zero_fin (by omega)⟩)
      (CG_adj_rr.2 (compl_adj_cdist.2 h12))
      (CG_adj_rl.2 ⟨rfl, hj0⟩)
  · exact CG_edist_l0_lj_ge_four hn h

lemma CG_edist_lr_generic (hn : 8 ≤ n) {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    (CG n).edist (Sum.inl i) (Sum.inr j) = 2 := by
  refine le_antisymm ?_ ?_
  · by_cases h1 : cdist i j = 1
    · exact edist_le_two (CG_adj_ll.2 ((cdist_eq_one_iff i j).1 h1))
        (CG_adj_lr.2 ⟨rfl, hj⟩)
    · have h2 : 2 ≤ cdist i j := by
        have h0 : cdist i j ≠ 0 := by intro hh; exact hij ((cdist_eq_zero_iff i j).1 hh)
        omega
      exact edist_le_two (CG_adj_lr.2 ⟨rfl, hi⟩) (CG_adj_rr.2 (compl_adj_cdist.2 h2))
  · rw [← CP_edist_lr_two hn hij]
    exact CP_edist_le_CG _ _

lemma CG_edist_li_r0_far (hn : 8 ≤ n) {i : Fin n} (h : 2 ≤ cdist i (0 : Fin n)) :
    (CG n).edist (Sum.inl i) (Sum.inr (0 : Fin n)) = 2 := by
  have hi0 : i ≠ 0 := by
    intro hh; subst hh; simp [cdist_self] at h
  refine le_antisymm ?_ ?_
  · exact edist_le_two (CG_adj_lr.2 ⟨rfl, hi0⟩) (CG_adj_rr.2 (compl_adj_cdist.2 h))
  · exact two_le_edist (by simp) (by rw [CG_adj_lr]; simp)

lemma CG_edist_ll_one {i j : Fin n} (h : cdist i j = 1) :
    (CG n).edist (Sum.inl i) (Sum.inl j) = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.2 (CG_adj_ll.2 ((cdist_eq_one_iff i j).1 h))

lemma CG_edist_rr_eq (hn : 8 ≤ n) (i j : Fin n) :
    (CG n).edist (Sum.inr i) (Sum.inr j) = (CP n).edist (Sum.inr i) (Sum.inr j) := by
  by_cases hij : i = j
  · subst hij
    rw [SimpleGraph.edist_self, SimpleGraph.edist_self]
  · by_cases h1 : cdist i j = 1
    · have hCP : (CP n).edist (Sum.inr i) (Sum.inr j) = 2 := CP_edist_rr_two hn h1
      rw [hCP]
      refine le_antisymm ?_ ?_
      · have hadj : (cycleGraph n).Adj i j := (cdist_eq_one_iff i j).1 h1
        rw [cycleGraph_adj'] at hadj
        have hk1 : 2 ≤ cdist i (i + 3) := by
          have h3 := cdist_add_three_self (n := n) (by omega : 7 ≤ n) (i := i)
          rw [h3]; norm_num
        have hk2 : 2 ≤ cdist j (i + 3) := by
          rcases hadj with hadj | hadj
          · have hadj' : i - j = 1 := by
              apply Fin.ext
              rw [hadj, val_one_eq (by omega)]
            have hi : i = 1 + j := (sub_eq_iff_eq_add).1 hadj'
            have hji : j = i - 1 := by
              rw [eq_sub_iff_add_eq]
              rw [hi, add_comm]
            subst hji
            have hsub := cdist_sub_one_add_three (n := n) (by omega : 8 ≤ n) (i := i)
            rw [hsub]; norm_num
          · have hadj' : j - i = 1 := by
              apply Fin.ext
              rw [hadj, val_one_eq (by omega)]
            have hji : j = i + 1 := by
              have h' := (sub_eq_iff_eq_add).1 hadj'
              rw [add_comm] at h'
              exact h'
            subst hji
            have hadd := cdist_add_one_add_three (n := n) (by omega : 6 ≤ n) (i := i)
            rw [hadd]
        exact edist_le_two (CG_adj_rr.2 (compl_adj_cdist.2 hk1))
          (CG_adj_rr.2 (compl_adj_cdist.2 (by rw [cdist_comm]; exact hk2)))
      · rw [← hCP]
        exact CP_edist_le_CG _ _
    · have h2 : 2 ≤ cdist i j := by
        have h0 : cdist i j ≠ 0 := by intro hh; exact hij ((cdist_eq_zero_iff i j).1 hh)
        omega
      have hCP : (CP n).edist (Sum.inr i) (Sum.inr j) = 1 := CP_edist_rr_one hn h2
      rw [hCP]
      exact SimpleGraph.edist_eq_one_iff_adj.2
        (CG_adj_rr.2 (CP_adj_rr.1 (SimpleGraph.edist_eq_one_iff_adj.1 hCP)))

/-- The drop of the pair `(L i, L j)` when the matching edge `L0 R0` is deleted. -/
def deltaLL (i j : Fin n) : ℚ :=
  if 4 ≤ cdist i j ∧ (i = 0 ∨ j = 0) then 1 / 16 else 0

/-- The drop of the pair `(L i, R j)`. -/
def deltaLR (i j : Fin n) : ℚ :=
  if i = 0 ∧ j = 0 then 7 / 16
  else if i = 0 then (if cdist (0 : Fin n) j = 1 then 0 else 1 / 8)
  else if j = 0 then (if cdist i (0 : Fin n) = 1 then 1 / 8 else 0)
  else 0

def deltaRL (i j : Fin n) : ℚ := deltaLR j i

def delta (x y : Fin n ⊕ Fin n) : ℚ :=
  match x, y with
  | Sum.inl i, Sum.inl j => deltaLL i j
  | Sum.inl i, Sum.inr j => deltaLR i j
  | Sum.inr i, Sum.inl j => deltaRL i j
  | Sum.inr i, Sum.inr j => 0

lemma CG_edist_ll_four_left (hn : 8 ≤ n) {j : Fin n} (h : 4 ≤ cdist (0 : Fin n) j) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inl j) = 4 :=
  CG_edist_l0_lj_four hn h

lemma CG_edist_ll_four_right (hn : 8 ≤ n) {i : Fin n} (h : 4 ≤ cdist i (0 : Fin n)) :
    (CG n).edist (Sum.inl i) (Sum.inl (0 : Fin n)) = 4 := by
  rw [SimpleGraph.edist_comm]
  exact CG_edist_l0_lj_four hn (by rwa [cdist_comm] at h)

lemma CG_edist_ll_three_left (hn : 8 ≤ n) {j : Fin n} (h : cdist (0 : Fin n) j = 3) :
    (CG n).edist (Sum.inl (0 : Fin n)) (Sum.inl j) = 3 := by
  rcases (cdist_zero_eq_three_iff (by omega) j).1 h with rfl | rfl
  · exact CG_edist_ll_three_zero hn
  · exact CG_edist_ll_three_zero_neg hn

lemma CG_edist_ll_three_right (hn : 8 ≤ n) {i : Fin n} (h : cdist i (0 : Fin n) = 3) :
    (CG n).edist (Sum.inl i) (Sum.inl (0 : Fin n)) = 3 := by
  rw [SimpleGraph.edist_comm]
  exact CG_edist_ll_three_left hn (by rw [cdist_comm]; exact h)

lemma weight_delta_ll (hn : 8 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    weight ((CG n).edist (Sum.inl i) (Sum.inl j)) =
      weight ((CP n).edist (Sum.inl i) (Sum.inl j)) - deltaLL i j := by
  have hcases : cdist i j = 0 ∨ cdist i j = 1 ∨ cdist i j = 2 ∨
      cdist i j = 3 ∨ 4 ≤ cdist i j := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · exact absurd ((cdist_eq_zero_iff i j).1 h0) hij
  · have hCP : (CP n).edist (Sum.inl i) (Sum.inl j) = 1 := CP_edist_ll_one hn h1
    have hCG : (CG n).edist (Sum.inl i) (Sum.inl j) = 1 := CG_edist_ll_one h1
    rw [hCP, hCG, deltaLL, if_neg (by rintro ⟨hc, -⟩; omega)]
    norm_num
  · have hCP : (CP n).edist (Sum.inl i) (Sum.inl j) = 2 := CP_edist_ll_two hn h2
    have hCG : (CG n).edist (Sum.inl i) (Sum.inl j) = 2 := CG_edist_ll_two hn h2
    rw [hCP, hCG, deltaLL, if_neg (by rintro ⟨hc, -⟩; omega)]
    norm_num
  · have hCP : (CP n).edist (Sum.inl i) (Sum.inl j) = 3 := CP_edist_ll_three hn (by omega)
    have hCG : (CG n).edist (Sum.inl i) (Sum.inl j) = 3 := by
      by_cases hi : i = 0
      · subst hi
        exact CG_edist_ll_three_left hn h3
      · by_cases hj : j = 0
        · subst hj
          exact CG_edist_ll_three_right hn h3
        · exact CG_edist_ll_three_nonzero hn hi hj (by omega)
    rw [hCP, hCG, deltaLL, if_neg (by rintro ⟨hc, -⟩; omega)]
    norm_num
  · by_cases hz : i = 0 ∨ j = 0
    · have hCP : (CP n).edist (Sum.inl i) (Sum.inl j) = 3 := CP_edist_ll_three hn (by omega)
      have hCG : (CG n).edist (Sum.inl i) (Sum.inl j) = 4 := by
        rcases hz with hz | hz
        · subst hz
          exact CG_edist_ll_four_left hn h4
        · subst hz
          exact CG_edist_ll_four_right hn h4
      rw [hCP, hCG, weight_three, weight_four, deltaLL, if_pos ⟨h4, hz⟩]
      norm_num
    · have hi : i ≠ 0 := fun hh => hz (Or.inl hh)
      have hj : j ≠ 0 := fun hh => hz (Or.inr hh)
      have hCP : (CP n).edist (Sum.inl i) (Sum.inl j) = 3 := CP_edist_ll_three hn (by omega)
      have hCG : (CG n).edist (Sum.inl i) (Sum.inl j) = 3 :=
        CG_edist_ll_three_nonzero hn hi hj (by omega)
      rw [hCP, hCG, deltaLL, if_neg (by rintro ⟨-, h⟩; exact hz h)]
      norm_num

lemma weight_delta_lr (hn : 8 ≤ n) (i j : Fin n) :
    weight ((CG n).edist (Sum.inl i) (Sum.inr j)) =
      weight ((CP n).edist (Sum.inl i) (Sum.inr j)) - deltaLR i j := by
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      rw [CG_edist_l0_r0 hn, CP_edist_lr hn, if_pos rfl,
        deltaLR, if_pos ⟨rfl, rfl⟩, weight_one, weight_four]
      norm_num
    · have hCP : (CP n).edist (Sum.inl (0 : Fin n)) (Sum.inr j) = 2 := by
        rw [CP_edist_lr hn, if_neg (by intro h; exact hj h.symm)]
      by_cases hcj : cdist (0 : Fin n) j = 1
      · rcases (cdist_zero_eq_one_iff (by omega) j).1 hcj with rfl | rfl
        · rw [CG_edist_l0_r1 hn, hCP, deltaLR,
            if_neg (by rintro ⟨-, h⟩; exact hj h), if_pos rfl, if_pos hcj,
            weight_two]
          norm_num
        · rw [CG_edist_l0_rneg1 hn, hCP, deltaLR,
            if_neg (by rintro ⟨-, h⟩; exact hj h), if_pos rfl, if_pos hcj,
            weight_two]
          norm_num
      · have h2 : 2 ≤ cdist (0 : Fin n) j := by
          have h0 : cdist (0 : Fin n) j ≠ 0 := by
            intro hh; exact hj ((cdist_eq_zero_iff 0 j).1 hh).symm
          omega
        rw [CG_edist_l0_rj_far hn h2, hCP, deltaLR,
          if_neg (by rintro ⟨-, h⟩; exact hj h), if_pos rfl, if_neg hcj,
          weight_two, weight_three]
        norm_num
  · by_cases hj : j = 0
    · subst hj
      have hCP : (CP n).edist (Sum.inl i) (Sum.inr (0 : Fin n)) = 2 := by
        rw [CP_edist_lr hn, if_neg hi]
      by_cases hci : cdist i (0 : Fin n) = 1
      · have hz : i = 1 ∨ i = -1 := by
          have h' : cdist (0 : Fin n) i = 1 := by rw [cdist_comm]; exact hci
          exact (cdist_zero_eq_one_iff (by omega) i).1 h'
        rcases hz with rfl | rfl
        · rw [CG_edist_l1_r0 hn, hCP, deltaLR,
            if_neg (by rintro ⟨h, -⟩; exact hi h), if_neg hi, if_pos rfl, if_pos hci,
            weight_two, weight_three]
          norm_num
        · rw [CG_edist_lneg1_r0 hn, hCP, deltaLR,
            if_neg (by rintro ⟨h, -⟩; exact hi h), if_neg hi, if_pos rfl, if_pos hci,
            weight_two, weight_three]
          norm_num
      · have h2 : 2 ≤ cdist i (0 : Fin n) := by
          have h0 : cdist i (0 : Fin n) ≠ 0 := by
            intro hh; exact hi ((cdist_eq_zero_iff i 0).1 hh)
          omega
        rw [CG_edist_li_r0_far hn h2, hCP, deltaLR,
          if_neg (by rintro ⟨h, -⟩; exact hi h), if_neg hi, if_pos rfl, if_neg hci,
          weight_two]
        norm_num
    · by_cases hij : i = j
      · subst hij
        rw [CP_edist_lr hn, if_pos rfl, deltaLR,
          if_neg (by rintro ⟨-, h⟩; exact hj h), if_neg hi, if_neg hj]
        have hCG : (CG n).edist (Sum.inl i) (Sum.inr i) = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.2 (CG_adj_lr.2 ⟨rfl, hi⟩)
        rw [hCG]
        norm_num
      · rw [CG_edist_lr_generic hn hi hj hij, CP_edist_lr hn, if_neg hij,
          deltaLR, if_neg (by rintro ⟨-, h⟩; exact hj h), if_neg hi, if_neg hj,
          weight_two]
        norm_num

lemma weight_delta_rl (hn : 8 ≤ n) (i j : Fin n) :
    weight ((CG n).edist (Sum.inr i) (Sum.inl j)) =
      weight ((CP n).edist (Sum.inr i) (Sum.inl j)) - deltaRL i j := by
  have hCG : (CG n).edist (Sum.inr i) (Sum.inl j) = (CG n).edist (Sum.inl j) (Sum.inr i) := by
    rw [SimpleGraph.edist_comm]
  have hCP : (CP n).edist (Sum.inr i) (Sum.inl j) = (CP n).edist (Sum.inl j) (Sum.inr i) := by
    rw [SimpleGraph.edist_comm]
  rw [hCG, hCP]
  simpa [deltaRL] using weight_delta_lr hn j i

lemma weight_delta_rr (hn : 8 ≤ n) (i j : Fin n) :
    weight ((CG n).edist (Sum.inr i) (Sum.inr j)) =
      weight ((CP n).edist (Sum.inr i) (Sum.inr j)) - 0 := by
  rw [CG_edist_rr_eq hn i j]
  norm_num

lemma one_ne_neg_one_fin (hn : 3 ≤ n) : (1 : Fin n) ≠ -1 := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_one_eq (by omega), val_neg_one (by omega)] at h'
  omega

lemma card_cdist_zero_eq_one (hn : 8 ≤ n) :
    (Finset.univ.filter (fun j : Fin n => cdist (0 : Fin n) j = 1)).card = 2 := by
  have hset : (Finset.univ.filter (fun j : Fin n => cdist (0 : Fin n) j = 1)) =
      ({1, -1} : Finset (Fin n)) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact (cdist_zero_eq_one_iff (by omega) j).1 h
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_univ _, (cdist_zero_eq_one_iff (by omega) (1 : Fin n)).2 (Or.inl rfl)⟩
      · exact ⟨Finset.mem_univ _, (cdist_zero_eq_one_iff (by omega) (-1 : Fin n)).2 (Or.inr rfl)⟩
  rw [hset, Finset.card_pair (one_ne_neg_one_fin (by omega))]

lemma card_cdist_zero_ge_four (hn : 8 ≤ n) :
    (Finset.univ.filter (fun j : Fin n => 4 ≤ cdist (0 : Fin n) j)).card = n - 7 := by
  let f : Fin (n - 7) → Fin n := fun k => ⟨k.val + 4, by have := k.isLt; omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have h := congrArg Fin.val hab
    simp [f] at h
    omega
  have himg : Finset.univ.image f = Finset.univ.filter (fun j : Fin n => 4 ≤ cdist (0 : Fin n) j) := by
    ext j
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, -, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [cdist_zero]
      show 4 ≤ min (k.val + 4) (n - (k.val + 4))
      have := k.isLt
      exact le_min (by omega) (by omega)
    · intro hj
      rw [Finset.mem_filter] at hj
      obtain ⟨-, h⟩ := hj
      rw [cdist_zero] at h
      have h1 : 4 ≤ j.val := le_trans h (min_le_left _ _)
      have h2 : 4 ≤ n - j.val := le_trans h (min_le_right _ _)
      refine ⟨⟨j.val - 4, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      simp [f]
      omega
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma sum_indicator {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℚ) :
    ∑ x, (if p x then c else 0) = ((Finset.univ.filter p).card : ℚ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma sum_deltaLL (hn : 8 ≤ n) :
    ∑ i : Fin n, ∑ j : Fin n, deltaLL i j = (2 * (n : ℚ) - 14) / 16 := by
  have hsplit : ∀ i j : Fin n, deltaLL i j =
      (if i = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0) +
      (if j = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0) := by
    intro i j
    rw [deltaLL]
    by_cases h4 : 4 ≤ cdist i j
    · by_cases hi : i = 0
      · subst hi
        by_cases hj0 : j = 0
        · subst hj0
          simp [cdist_self] at h4
        · simp [h4, hj0]
      · by_cases hj : j = 0
        · subst hj
          have h4' : 4 ≤ cdist i (0 : Fin n) := h4
          simp [hi, h4]
        · simp [hi, hj]
    · have h : ¬ 4 ≤ cdist i j := h4
      simp [h]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (if i = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0)) =
      (n - 7 : ℚ) / 16 := by
    rw [Finset.sum_comm]
    trans ∑ j : Fin n, (if 4 ≤ cdist (0 : Fin n) j then (1 / 16 : ℚ) else 0)
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · rw [sum_indicator, card_cdist_zero_ge_four hn]
      rw [Nat.cast_sub (by omega : 7 ≤ n)]
      ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, (if j = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0)) =
      (n - 7 : ℚ) / 16 := by
    trans ∑ i : Fin n, (if 4 ≤ cdist i (0 : Fin n) then (1 / 16 : ℚ) else 0)
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · trans ∑ i : Fin n, (if 4 ≤ cdist (0 : Fin n) i then (1 / 16 : ℚ) else 0)
      · apply Finset.sum_congr rfl
        intro i _
        rw [cdist_comm]
      · rw [sum_indicator, card_cdist_zero_ge_four hn]
        rw [Nat.cast_sub (by omega : 7 ≤ n)]
        ring
  calc ∑ i : Fin n, ∑ j : Fin n, deltaLL i j
      = ∑ i : Fin n, ∑ j : Fin n,
          ((if i = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0) +
           (if j = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (n - 7 : ℚ) / 16 + (n - 7 : ℚ) / 16 := by
        rw [show (∑ i : Fin n, ∑ j : Fin n,
          ((if i = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0) +
           (if j = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0))) =
          (∑ i : Fin n, ∑ j : Fin n, (if i = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0)) +
          (∑ i : Fin n, ∑ j : Fin n, (if j = 0 ∧ 4 ≤ cdist i j then (1 / 16 : ℚ) else 0)) from by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_add_distrib]]
        rw [h1, h2]
    _ = (2 * (n : ℚ) - 14) / 16 := by ring

lemma card_cdist_zero_eq_one' (hn : 8 ≤ n) :
    (Finset.univ.filter (fun i : Fin n => cdist i (0 : Fin n) = 1)).card = 2 := by
  have h : (Finset.univ.filter (fun i : Fin n => cdist i (0 : Fin n) = 1)) =
      (Finset.univ.filter (fun i : Fin n => cdist (0 : Fin n) i = 1)) := by
    apply Finset.filter_congr
    intro i _
    rw [cdist_comm]
  rw [h, card_cdist_zero_eq_one hn]

lemma sum_deltaLR (hn : 8 ≤ n) :
    ∑ i : Fin n, ∑ j : Fin n, deltaLR i j = (2 * (n : ℚ) + 5) / 16 := by
  have hrow0 : (∑ j : Fin n, deltaLR (0 : Fin n) j) = 7 / 16 + ((n : ℚ) - 3) / 8 := by
    have hbase : (∑ j : Fin n, (if cdist (0 : Fin n) j = 1 then (0 : ℚ) else 1 / 8)) =
        (n : ℚ) / 8 - 2 / 8 := by
      have hrew : ∀ j : Fin n, (if cdist (0 : Fin n) j = 1 then (0 : ℚ) else 1 / 8) =
          (1 / 8 : ℚ) - (if cdist (0 : Fin n) j = 1 then 1 / 8 else 0) := by
        intro j; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun j _ => hrew j, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, sum_indicator, card_cdist_zero_eq_one hn]
      ring
    have hpoint : ∀ j : Fin n, deltaLR (0 : Fin n) j =
        (if cdist (0 : Fin n) j = 1 then (0 : ℚ) else 1 / 8) +
        (if j = 0 then 7 / 16 - 1 / 8 else 0) := by
      intro j
      rw [deltaLR]
      by_cases hj : j = 0
      · subst hj
        rw [cdist_self]
        simp
      · by_cases hc : cdist (0 : Fin n) j = 1
        · have hne : (0 : Fin n) ≠ j := by intro h; exact hj h.symm
          simp [hj, hc, hne]
        · have hne : ¬ (j = 0) := hj
          simp [hj, hc, hne]
    calc (∑ j : Fin n, deltaLR (0 : Fin n) j)
        = ∑ j : Fin n, ((if cdist (0 : Fin n) j = 1 then (0 : ℚ) else 1 / 8) +
            (if j = 0 then 7 / 16 - 1 / 8 else 0)) :=
          Finset.sum_congr rfl fun j _ => hpoint j
      _ = (∑ j : Fin n, (if cdist (0 : Fin n) j = 1 then (0 : ℚ) else 1 / 8)) +
          (∑ j : Fin n, (if j = 0 then 7 / 16 - 1 / 8 else 0)) := by
          rw [Finset.sum_add_distrib]
      _ = ((n : ℚ) / 8 - 2 / 8) + (7 / 16 - 1 / 8) := by
          rw [hbase]
          rw [Finset.sum_ite_eq']
          simp
      _ = 7 / 16 + ((n : ℚ) - 3) / 8 := by ring
  have hrowi : ∀ i : Fin n, i ≠ 0 → (∑ j : Fin n, deltaLR i j) =
      (if cdist i (0 : Fin n) = 1 then (1 / 8 : ℚ) else 0) := by
    intro i hi
    rw [Finset.sum_eq_single (0 : Fin n)]
    · rw [deltaLR]
      simp [hi]
    · intro j _ hj
      rw [deltaLR]
      by_cases hcj : j = 0
      · exact absurd hcj hj
      · simp [hi, hcj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hsumi : (∑ i ∈ Finset.univ.erase (0 : Fin n), ∑ j : Fin n, deltaLR i j) = 2 / 8 := by
    have hcongr : (∑ i ∈ Finset.univ.erase (0 : Fin n), ∑ j : Fin n, deltaLR i j) =
        ∑ i ∈ Finset.univ.erase (0 : Fin n), (if cdist i (0 : Fin n) = 1 then (1 / 8 : ℚ) else 0) :=
      Finset.sum_congr rfl fun i hi => hrowi i (Finset.mem_erase.1 hi).1
    rw [hcongr]
    have hfull : (∑ i : Fin n, (if cdist i (0 : Fin n) = 1 then (1 / 8 : ℚ) else 0)) = 2 / 8 := by
      rw [sum_indicator, card_cdist_zero_eq_one' hn]
      push_cast
      ring
    have hzero : (if cdist (0 : Fin n) (0 : Fin n) = 1 then (1 / 8 : ℚ) else 0) = 0 := by
      simp [cdist_self]
    have hdiff := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun i => if cdist i (0 : Fin n) = 1 then (1 / 8 : ℚ) else 0) (Finset.mem_univ (0 : Fin n))
    rw [hzero, add_zero] at hdiff
    rw [hdiff, hfull]
  have htotal : (∑ i : Fin n, ∑ j : Fin n, deltaLR i j) =
      (∑ j : Fin n, deltaLR (0 : Fin n) j) +
        (∑ i ∈ Finset.univ.erase (0 : Fin n), ∑ j : Fin n, deltaLR i j) := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun i => ∑ j : Fin n, deltaLR i j) (Finset.mem_univ (0 : Fin n))
    rw [← h]
    ring
  rw [htotal, hrow0, hsumi]
  ring

lemma sum_erase_inl (i : Fin n) (g : Fin n ⊕ Fin n → ℚ) :
    ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inl i), g y =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, g (Sum.inl j) +
      ∑ j : Fin n, g (Sum.inr j) := by
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin n ⊕ Fin n)) g
    (Finset.mem_univ (Sum.inl i))
  have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun j => g (Sum.inl j))
    (Finset.mem_univ i)
  rw [Fintype.sum_sum_type] at h1
  linarith

lemma sum_erase_inr (i : Fin n) (g : Fin n ⊕ Fin n → ℚ) :
    ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr i), g y =
      ∑ j : Fin n, g (Sum.inl j) +
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, g (Sum.inr j) := by
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin n ⊕ Fin n)) g
    (Finset.mem_univ (Sum.inr i))
  have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun j => g (Sum.inr j))
    (Finset.mem_univ i)
  rw [Fintype.sum_sum_type] at h1
  linarith

lemma sum_sum_erase (f : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ) :
    ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, f x y =
      ((∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, f (Sum.inl i) (Sum.inl j)) +
       (∑ i : Fin n, ∑ j : Fin n, f (Sum.inl i) (Sum.inr j))) +
      ((∑ i : Fin n, ∑ j : Fin n, f (Sum.inr i) (Sum.inl j)) +
       (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, f (Sum.inr i) (Sum.inr j))) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [show (∑ i : Fin n, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inl i),
        f (Sum.inl i) y) =
        ∑ i : Fin n, ((∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, f (Sum.inl i) (Sum.inl j)) +
          (∑ j : Fin n, f (Sum.inl i) (Sum.inr j))) from by
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_erase_inl]]
    rw [Finset.sum_add_distrib]
  · rw [show (∑ i : Fin n, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr i),
        f (Sum.inr i) y) =
        ∑ i : Fin n, ((∑ j : Fin n, f (Sum.inr i) (Sum.inl j)) +
          (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, f (Sum.inr i) (Sum.inr j))) from by
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_erase_inr]]
    rw [Finset.sum_add_distrib]

lemma weight_delta (hn : 8 ≤ n) {x y : Fin n ⊕ Fin n} (hxy : x ≠ y) :
    weight ((CG n).edist x y) = weight ((CP n).edist x y) - delta x y := by
  rcases x with i | i <;> rcases y with j | j
  · simp only [delta]
    exact weight_delta_ll hn (by simpa using hxy)
  · simp only [delta]
    exact weight_delta_lr hn i j
  · simp only [delta]
    exact weight_delta_rl hn i j
  · simp only [delta]
    exact weight_delta_rr hn i j

lemma sum_delta (hn : 8 ≤ n) :
    ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, delta x y =
      (3 * (n : ℚ) - 2) / 8 := by
  rw [sum_sum_erase]
  simp only [delta]
  have hLL : (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, deltaLL i j) =
      (2 * (n : ℚ) - 14) / 16 := by
    rw [← sum_deltaLL hn]
    apply Finset.sum_congr rfl
    intro i _
    have hzero : deltaLL i i = 0 := by
      rw [deltaLL]
      have : cdist i i = 0 := cdist_self i
      simp [this]
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun j => deltaLL i j) (Finset.mem_univ i)
    rw [hzero, add_zero] at h
    rw [h]
  have hLR : (∑ i : Fin n, ∑ j : Fin n, deltaLR i j) = (2 * (n : ℚ) + 5) / 16 :=
    sum_deltaLR hn
  have hRL : (∑ i : Fin n, ∑ j : Fin n, deltaRL i j) = (2 * (n : ℚ) + 5) / 16 := by
    rw [show (∑ i : Fin n, ∑ j : Fin n, deltaRL i j) =
        ∑ i : Fin n, ∑ j : Fin n, deltaLR j i from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => rfl]
    rw [Finset.sum_comm]
    exact sum_deltaLR hn
  have hRR : (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, (0 : ℚ)) = 0 := by
    simp
  rw [hLL, hLR, hRL, hRR]
  ring

lemma closeness_CG (hn : 8 ≤ n) :
    closeness (CG n) = closeness (CP n) - (3 * (n : ℚ) - 2) / 8 := by
  have hstep : closeness (CG n) =
      ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
        (weight ((CP n).edist x y) - delta x y) := by
    simp only [closeness]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y hy
    exact weight_delta hn (Finset.mem_erase.1 hy).1.symm
  rw [hstep]
  have hsplit : (∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
      (weight ((CP n).edist x y) - delta x y)) =
      (∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, weight ((CP n).edist x y)) -
      (∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, delta x y) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_sub_distrib]
  rw [hsplit, sum_delta hn]
  simp only [closeness]

/-! ### Rotation isomorphisms -/

def rotEquiv (a : Fin n) : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) :=
  Equiv.sumCongr (Equiv.addRight a) (Equiv.addRight a)

lemma rotEquiv_inl (a i : Fin n) : rotEquiv a (Sum.inl i) = Sum.inl (i + a) := rfl
lemma rotEquiv_inr (a i : Fin n) : rotEquiv a (Sum.inr i) = Sum.inr (i + a) := rfl

lemma cycle_adj_add_add (a i j : Fin n) :
    (cycleGraph n).Adj (i + a) (j + a) ↔ (cycleGraph n).Adj i j := by
  rw [cycleGraph_adj', cycleGraph_adj']
  have h1 : (i + a) - (j + a) = i - j := by abel_nf
  have h2 : (j + a) - (i + a) = j - i := by abel_nf
  rw [h1, h2]

lemma compl_adj_add_add (a i j : Fin n) :
    (cycleGraph n)ᶜ.Adj (i + a) (j + a) ↔ (cycleGraph n)ᶜ.Adj i j := by
  rw [compl_adj, compl_adj]
  constructor
  · rintro ⟨hne, hnon⟩
    exact ⟨fun h => hne (by rw [h]), fun h => hnon ((cycle_adj_add_add a i j).2 h)⟩
  · rintro ⟨hne, hnon⟩
    exact ⟨fun h => hne (add_right_cancel h), fun h => hnon ((cycle_adj_add_add a i j).1 h)⟩

def rotIso (a : Fin n) : CP n ≃g CP n where
  toEquiv := rotEquiv a
  map_rel_iff' := by
    intro x y
    rcases x with i | i <;> rcases y with j | j
    · change (CP n).Adj (Sum.inl (i + a)) (Sum.inl (j + a)) ↔ (CP n).Adj (Sum.inl i) (Sum.inl j)
      rw [CP_adj_ll, CP_adj_ll]
      exact cycle_adj_add_add a i j
    · change (CP n).Adj (Sum.inl (i + a)) (Sum.inr (j + a)) ↔ (CP n).Adj (Sum.inl i) (Sum.inr j)
      rw [CP_adj_lr, CP_adj_lr]
      exact add_right_cancel_iff
    · change (CP n).Adj (Sum.inr (i + a)) (Sum.inl (j + a)) ↔ (CP n).Adj (Sum.inr i) (Sum.inl j)
      rw [CP_adj_rl, CP_adj_rl]
      exact add_right_cancel_iff
    · change (CP n).Adj (Sum.inr (i + a)) (Sum.inr (j + a)) ↔ (CP n).Adj (Sum.inr i) (Sum.inr j)
      rw [CP_adj_rr, CP_adj_rr]
      exact compl_adj_add_add a i j

lemma sym2_map_rot_injective (a : Fin n) : Function.Injective (Sym2.map (rotEquiv a)) := by
  intro x y h
  have := congrArg (Sym2.map (rotEquiv a).symm) h
  simpa [Sym2.map_map, Function.comp_def, Sym2.map_id] using this

def rotIsoDelEdge (a : Fin n) (e : Sym2 (Fin n ⊕ Fin n)) :
    (CP n).deleteEdges {e} ≃g (CP n).deleteEdges {Sym2.map (rotEquiv a) e} where
  toEquiv := rotEquiv a
  map_rel_iff' := by
    intro x y
    rw [deleteEdges_adj, deleteEdges_adj]
    have hadj := (rotIso a).map_rel_iff' (a := x) (b := y)
    have hset : Sym2.map (rotEquiv a) (s(x, y)) ∈
        ({Sym2.map (rotEquiv a) e} : Set (Sym2 (Fin n ⊕ Fin n))) ↔
        s(x, y) ∈ ({e} : Set (Sym2 (Fin n ⊕ Fin n))) := by
      simp only [Set.mem_singleton_iff]
      exact ⟨fun h => sym2_map_rot_injective a h, fun h => by rw [h]⟩
    constructor
    · rintro ⟨hφ, hne⟩
      exact ⟨hadj.1 hφ, fun hmem => hne (hset.2 hmem)⟩
    · rintro ⟨hxy, hne⟩
      exact ⟨hadj.2 hxy, fun hmem => hne (hset.1 hmem)⟩

lemma closeness_delete_matching (hn : 8 ≤ n) (a : Fin n) :
    closeness ((CP n).deleteEdges {s(Sum.inl a, Sum.inr a)}) =
      closeness (CP n) - (3 * (n : ℚ) - 2) / 8 := by
  have hmap : Sym2.map (rotEquiv a) s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n)) =
      s(Sum.inl a, Sum.inr a) := by
    rw [Sym2.map_mk]
    simp [rotEquiv]
  have hiso : (CP n).deleteEdges {s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n))} ≃g
      (CP n).deleteEdges {s(Sum.inl a, Sum.inr a)} := by
    have h := rotIsoDelEdge a s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n))
    rwa [hmap] at h
  rw [← closeness_of_iso hiso]
  exact closeness_CG hn


end Dangalchev2026


set_option autoImplicit false

namespace Dangalchev2026
open SimpleGraph

variable {n : ℕ} [NeZero n]

/-! ## Basic weight lemmas -/

lemma half_pow_le_half_pow {m k : ℕ} (h : m ≤ k) : (1/2:ℚ)^k ≤ (1/2:ℚ)^m := by
  have h1 : (2:ℚ)^m ≤ 2^k := pow_le_pow_right₀ (by norm_num) h
  have h2 : (0:ℚ) < 2^m := pow_pos (by norm_num) m
  have hk : (1/2:ℚ)^k = ((2:ℚ)^k)⁻¹ := by
    rw [show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
  have hm : (1/2:ℚ)^m = ((2:ℚ)^m)⁻¹ := by
    rw [show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
  rw [hk, hm]
  exact (inv_le_inv₀ (by positivity) h2).2 h1

lemma weight_nonneg (d : ℕ∞) : 0 ≤ weight d := by
  unfold weight
  split_ifs with h
  · norm_num
  · positivity

lemma weight_le_weight {a b : ℕ∞} (h : a ≤ b) : weight b ≤ weight a := by
  by_cases hb : b = ⊤
  · rw [hb, weight_top]
    exact weight_nonneg a
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb h
    simp only [weight, if_neg hb, if_neg ha]
    exact half_pow_le_half_pow (ENat.toNat_le_toNat h hb)

/-! ## The deleted edge and the graph `H` -/

/-- The deleted right-right edge `R_0 R_d`. -/
def eRR (d : Fin n) : Sym2 (Fin n ⊕ Fin n) :=
  s(Sum.inr (0 : Fin n), Sum.inr d)

/-- `CP n` with the right-right edge `R_0 R_d` deleted. -/
abbrev H (d : Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  (CP n).deleteEdges {eRR d}

lemma H_le_CP (d : Fin n) : H d ≤ CP n := deleteEdges_le _

lemma CP_edist_le_H (d : Fin n) (x y : Fin n ⊕ Fin n) :
    (CP n).edist x y ≤ (H d).edist x y :=
  edist_le_of_le (H_le_CP d) x y

lemma H_adj_of_CP {d : Fin n} {x y : Fin n ⊕ Fin n}
    (h : (CP n).Adj x y) (hne : s(x, y) ≠ eRR d) : (H d).Adj x y := by
  rw [H, deleteEdges_adj]
  exact ⟨h, by simpa using hne⟩

lemma H_adj_rr_of {d : Fin n} {i j : Fin n}
    (h : (cycleGraph n)ᶜ.Adj i j) (hne : s(Sum.inr i, Sum.inr j) ≠ eRR d) :
    (H d).Adj (Sum.inr i) (Sum.inr j) :=
  H_adj_of_CP (CP_adj_rr.2 h) hne

lemma H_adj_ll_of {d : Fin n} {i j : Fin n}
    (h : (cycleGraph n).Adj i j) :
    (H d).Adj (Sum.inl i) (Sum.inl j) :=
  H_adj_of_CP (CP_adj_ll.2 h) (by simp [eRR])

lemma H_adj_lr_of {d : Fin n} {i j : Fin n} (h : i = j) :
    (H d).Adj (Sum.inl i) (Sum.inr j) :=
  H_adj_of_CP (CP_adj_lr.2 h) (by simp [eRR])

lemma H_adj_rl_of {d : Fin n} {i j : Fin n} (h : i = j) :
    (H d).Adj (Sum.inr i) (Sum.inl j) :=
  H_adj_of_CP (CP_adj_rl.2 h) (by simp [eRR])

/-! ## Non-membership of the deleted edge -/

lemma sym2_inl_left_ne_eRR (d : Fin n) (x : Fin n ⊕ Fin n) (i : Fin n) :
    s(Sum.inl i, x) ≠ eRR d := by
  intro h
  rw [eRR, Sym2.eq_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1

lemma sym2_right_inl_ne_eRR (d : Fin n) (x : Fin n ⊕ Fin n) (i : Fin n) :
    s(x, Sum.inl i) ≠ eRR d := by
  intro h
  rw [eRR, Sym2.eq_iff] at h
  rcases h with ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp at h2

lemma sym2_inr_inr_ne_eRR_of {d : Fin n} {i j : Fin n}
    (h : ¬ ((i = 0 ∧ j = d) ∨ (i = d ∧ j = 0))) :
    s(Sum.inr i, Sum.inr j) ≠ eRR d := by
  intro hh
  rw [eRR, Sym2.eq_iff] at hh
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h (Or.inl ⟨Sum.inr.inj h1, Sum.inr.inj h2⟩)
  · exact h (Or.inr ⟨Sum.inr.inj h1, Sum.inr.inj h2⟩)

lemma sym2_r0_rk_ne_eRR {d k : Fin n} (h0d : (0 : Fin n) ≠ d) (hk : k ≠ d) :
    s(Sum.inr (0 : Fin n), Sum.inr k) ≠ eRR d := by
  apply sym2_inr_inr_ne_eRR_of
  intro hh
  rcases hh with ⟨-, h⟩ | ⟨h0, -⟩
  · exact hk h
  · exact h0d h0

lemma sym2_rk_rd_ne_eRR {d k : Fin n} (h0d : (0 : Fin n) ≠ d) (hk : k ≠ 0) :
    s(Sum.inr k, Sum.inr d) ≠ eRR d := by
  apply sym2_inr_inr_ne_eRR_of
  intro hh
  rcases hh with ⟨h, -⟩ | ⟨-, h⟩
  · exact hk h
  · exact h0d h.symm

/-! ## The pointwise drop `delta` -/

/-- Pointwise allowed drop of the weight.  The values are chosen so that the total
over all ordered pairs is at most `7/4`. -/
def dd (d : Fin n) (x y : Fin n ⊕ Fin n) : ℚ :=
  (if x = Sum.inr (0 : Fin n) ∧ y = Sum.inr d then 1/4 else 0) +
  (if x = Sum.inr d ∧ y = Sum.inr (0 : Fin n) then 1/4 else 0) +
  (if x = Sum.inl (0 : Fin n) ∧ y = Sum.inr d then 1/4 else 0) +
  (if x = Sum.inr d ∧ y = Sum.inl (0 : Fin n) then 1/4 else 0) +
  (if x = Sum.inr (0 : Fin n) ∧ y = Sum.inl d then 1/4 else 0) +
  (if x = Sum.inl d ∧ y = Sum.inr (0 : Fin n) then 1/4 else 0) +
  (if x = Sum.inl (0 : Fin n) ∧ y = Sum.inl d then
    (if 3 ≤ cdist (0 : Fin n) d then 1/8 else 0) else 0) +
  (if x = Sum.inl d ∧ y = Sum.inl (0 : Fin n) then
    (if 3 ≤ cdist (0 : Fin n) d then 1/8 else 0) else 0)

lemma sum_delta_le (d : Fin n) (hd : 2 ≤ cdist (0 : Fin n) d) :
    ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, dd d x y ≤ 2 := by
  have h0d : (0 : Fin n) ≠ d := by
    intro h
    rw [h, cdist_self] at hd
    omega
  have hne_inr : (Sum.inr (0 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inr d := by
    simpa using h0d
  have hne_inl : (Sum.inl (0 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inl d := by
    simpa using h0d
  have hcalc :
      ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, dd d x y =
        (1/4 + 1/4 + 1/4 + 1/4 + 1/4 + 1/4 +
          (if 3 ≤ cdist (0 : Fin n) d then 1/8 else 0) +
          (if 3 ≤ cdist (0 : Fin n) d then 1/8 else 0)) := by
    simp only [dd, Finset.sum_add_distrib]
    rw [sum_delta_pair (Sum.inr (0 : Fin n)) (Sum.inr d) hne_inr (1/4),
      sum_delta_pair (Sum.inr d) (Sum.inr (0 : Fin n)) hne_inr.symm (1/4),
      sum_delta_pair (Sum.inl (0 : Fin n)) (Sum.inr d) (by simp) (1/4),
      sum_delta_pair (Sum.inr d) (Sum.inl (0 : Fin n)) (by simp) (1/4),
      sum_delta_pair (Sum.inr (0 : Fin n)) (Sum.inl d) (by simp) (1/4),
      sum_delta_pair (Sum.inl d) (Sum.inr (0 : Fin n)) (by simp) (1/4),
      sum_delta_pair (Sum.inl (0 : Fin n)) (Sum.inl d) hne_inl
        (if 3 ≤ cdist (0 : Fin n) d then 1/8 else 0),
      sum_delta_pair (Sum.inl d) (Sum.inl (0 : Fin n)) hne_inl.symm
        (if 3 ≤ cdist (0 : Fin n) d then 1/8 else 0)]
  rw [hcalc]
  split_ifs <;> norm_num

/-! ## Small cyclic-distance computations -/

lemma cdist_zero_four (hn : 8 ≤ n) : cdist (0 : Fin n) (4 : Fin n) = 4 := by
  rw [cdist_zero]
  have h4 : ((4 : Fin n)).val = 4 := by
    simp [Nat.mod_eq_of_lt (by omega : 4 < n)]
  rw [h4]
  rw [min_eq_left (by omega : 4 ≤ n - 4)]

lemma two_le_cdist_zero_three (hn : 8 ≤ n) : 2 ≤ cdist (0 : Fin n) (3 : Fin n) := by
  rw [cdist_zero, val_three_eq (by omega)]
  exact le_min (by norm_num) (by omega)

lemma two_le_cdist_zero_four (hn : 8 ≤ n) : 2 ≤ cdist (0 : Fin n) (4 : Fin n) := by
  rw [cdist_zero_four hn]
  norm_num

lemma two_le_cdist_zero_five (hn : 8 ≤ n) : 2 ≤ cdist (0 : Fin n) (5 : Fin n) := by
  rw [cdist_zero]
  have h5 : ((5 : Fin n)).val = 5 := by
    simp [Nat.mod_eq_of_lt (by omega : 5 < n)]
  rw [h5]
  exact le_min (by norm_num) (by omega)

lemma two_le_cdist_zero_six (hn : 8 ≤ n) : 2 ≤ cdist (0 : Fin n) (6 : Fin n) := by
  rw [cdist_zero]
  have h6 : ((6 : Fin n)).val = 6 := by
    simp [Nat.mod_eq_of_lt (by omega : 6 < n)]
  rw [h6]
  exact le_min (by norm_num) (by omega)

lemma cdist_add_two_self (hn : 8 ≤ n) (i : Fin n) : cdist i (i + 2) = 2 := by
  have h := cdist_add_add (a := i) (i := (0 : Fin n)) (j := (2 : Fin n))
  rw [zero_add, add_comm (2 : Fin n) i] at h
  rw [h, cdist_zero_eq_two_iff (by omega)]
  exact Or.inl rfl

lemma cdist_add_four_self (hn : 8 ≤ n) (i : Fin n) : cdist i (i + 4) = 4 := by
  have h := cdist_add_add (a := i) (i := (0 : Fin n)) (j := (4 : Fin n))
  rw [zero_add, add_comm (4 : Fin n) i] at h
  rw [h, cdist_zero_four hn]

lemma two_le_cdist_add_five_self (hn : 8 ≤ n) (i : Fin n) :
    2 ≤ cdist i (i + 5) := by
  have h := cdist_add_add (a := i) (i := (0 : Fin n)) (j := (5 : Fin n))
  rw [zero_add, add_comm (5 : Fin n) i] at h
  rw [h]
  exact two_le_cdist_zero_five hn

lemma cdist_one_four (hn : 8 ≤ n) : cdist (1 : Fin n) (4 : Fin n) = 3 := by
  have h := cdist_add_add (a := 1) (i := (0 : Fin n)) (j := (3 : Fin n))
  rw [zero_add, three_add_one_eq (by omega)] at h
  rw [h, cdist_zero_three (by omega)]

lemma cdist_one_five (hn : 8 ≤ n) : cdist (1 : Fin n) (5 : Fin n) = 4 := by
  have h := cdist_add_add (a := 1) (i := (0 : Fin n)) (j := (4 : Fin n))
  rw [zero_add] at h
  have h45 : (4 : Fin n) + 1 = 5 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 4 + 1 < n)]
  rw [h45, cdist_zero_four hn] at h
  exact h

lemma cdist_neg_one_four (hn : 8 ≤ n) : cdist (-1 : Fin n) (4 : Fin n) = cdist (0 : Fin n) (5 : Fin n) := by
  have h := cdist_add_add (a := 1) (i := (-1 : Fin n)) (j := (4 : Fin n))
  have e0 : (-1 : Fin n) + 1 = 0 := by abel_nf
  have e1 : (4 : Fin n) + 1 = 5 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 4 + 1 < n)]
  rw [e0, e1] at h
  exact h.symm

lemma cdist_neg_one_five (hn : 8 ≤ n) : cdist (-1 : Fin n) (5 : Fin n) = cdist (0 : Fin n) (6 : Fin n) := by
  have h := cdist_add_add (a := 1) (i := (-1 : Fin n)) (j := (5 : Fin n))
  have e0 : (-1 : Fin n) + 1 = 0 := by abel_nf
  have e1 : (5 : Fin n) + 1 = 6 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 5 + 1 < n)]
  rw [e0, e1] at h
  exact h.symm

lemma cdist_add_one_add_four (hn : 8 ≤ n) (i : Fin n) :
    cdist (i + 1) (i + 4) = 3 := by
  have h := cdist_add_add (a := i) (i := (1 : Fin n)) (j := (4 : Fin n))
  rw [add_comm (1 : Fin n) i, add_comm (4 : Fin n) i] at h
  rw [h, cdist_one_four hn]

lemma cdist_add_one_add_five (hn : 8 ≤ n) (i : Fin n) :
    cdist (i + 1) (i + 5) = 4 := by
  have h := cdist_add_add (a := i) (i := (1 : Fin n)) (j := (5 : Fin n))
  rw [add_comm (1 : Fin n) i, add_comm (5 : Fin n) i] at h
  rw [h, cdist_one_five hn]

lemma two_le_cdist_sub_one_add_four (hn : 8 ≤ n) (i : Fin n) :
    2 ≤ cdist (i - 1) (i + 4) := by
  have h := cdist_add_add (a := i) (i := (-1 : Fin n)) (j := (4 : Fin n))
  have e0 : (-1 : Fin n) + i = i - 1 := by abel_nf
  have e1 : (4 : Fin n) + i = i + 4 := by abel_nf
  rw [e0, e1] at h
  rw [h, cdist_neg_one_four hn]
  exact two_le_cdist_zero_five hn

lemma two_le_cdist_sub_one_add_five (hn : 8 ≤ n) (i : Fin n) :
    2 ≤ cdist (i - 1) (i + 5) := by
  have h := cdist_add_add (a := i) (i := (-1 : Fin n)) (j := (5 : Fin n))
  have e0 : (-1 : Fin n) + i = i - 1 := by abel_nf
  have e1 : (5 : Fin n) + i = i + 5 := by abel_nf
  rw [e0, e1] at h
  rw [h, cdist_neg_one_five hn]
  exact two_le_cdist_zero_six hn

/-! ## Existence of common right-neighbours avoiding the deleted edge -/

lemma card_three_finset {α : Type*} [DecidableEq α] {c1 c2 c3 : α}
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) :
    ({c1, c2, c3} : Finset α).card = 3 := by
  have h1 : c1 ∉ ({c2, c3} : Finset α) := by simp [h12, h13]
  have h2 : c2 ∉ ({c3} : Finset α) := by simp [h23]
  rw [show ({c1, c2, c3} : Finset α) = insert c1 (insert c2 {c3}) from rfl,
    Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_singleton]

lemma exists_avoid_three {α : Type*} [DecidableEq α] {a b c1 c2 c3 : α}
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) :
    ∃ k, (k = c1 ∨ k = c2 ∨ k = c3) ∧ k ≠ a ∧ k ≠ b := by
  by_contra h
  have hmem : ∀ k : α, (k = c1 ∨ k = c2 ∨ k = c3) → k = a ∨ k = b := by
    intro k hk
    by_contra hkab
    apply h
    refine ⟨k, hk, ?_, ?_⟩
    · intro hka; exact hkab (Or.inl hka)
    · intro hkb; exact hkab (Or.inr hkb)
  have hsub : ({c1, c2, c3} : Finset α) ⊆ ({a, b} : Finset α) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    exact hmem k hk
  have hle := Finset.card_le_card hsub
  rw [card_three_finset h12 h13 h23] at hle
  have h2 : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
  omega

lemma add_three_ne_add_four (hn : 8 ≤ n) (i : Fin n) :
    i + 3 ≠ i + 4 := by
  intro h
  have h' := add_left_cancel h
  have hv := congrArg Fin.val h'
  rw [val_three_eq (by omega), val_four_eq (by omega)] at hv
  omega

lemma add_three_ne_add_five (hn : 8 ≤ n) (i : Fin n) :
    i + 3 ≠ i + 5 := by
  intro h
  have h' := add_left_cancel h
  have hv := congrArg Fin.val h'
  have h5 : ((5 : Fin n)).val = 5 := by
    simp [Nat.mod_eq_of_lt (by omega : 5 < n)]
  rw [val_three_eq (by omega), h5] at hv
  omega

lemma add_four_ne_add_five (hn : 8 ≤ n) (i : Fin n) :
    i + 4 ≠ i + 5 := by
  intro h
  have h' := add_left_cancel h
  have hv := congrArg Fin.val h'
  have h5 : ((5 : Fin n)).val = 5 := by
    simp [Nat.mod_eq_of_lt (by omega : 5 < n)]
  rw [val_four_eq (by omega), h5] at hv
  omega

lemma cdist_add_two_self_four (hn : 8 ≤ n) :
    cdist (2 : Fin n) (4 : Fin n) = 2 := by
  have h := cdist_add_two_self hn (i := (2 : Fin n))
  have e : (2 : Fin n) + 2 = 4 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 + 2 < n)]
  rwa [e] at h

lemma cdist_add_two_self_five (hn : 8 ≤ n) :
    cdist (3 : Fin n) (5 : Fin n) = 2 := by
  have h := cdist_add_two_self hn (i := (3 : Fin n))
  have e : (3 : Fin n) + 2 = 5 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 + 2 < n)]
  rwa [e] at h

lemma cdist_add_two_self_six (hn : 8 ≤ n) :
    cdist (4 : Fin n) (6 : Fin n) = 2 := by
  have h := cdist_add_two_self hn (i := (4 : Fin n))
  have e : (4 : Fin n) + 2 = 6 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 4 + 2 < n)]
  rwa [e] at h

lemma two_le_cdist_three_of_ne {d : Fin n} (hn : 8 ≤ n) (h2 : d ≠ 2) (h3 : d ≠ 3) (h4 : d ≠ 4) :
    2 ≤ cdist d (3 : Fin n) := by
  by_contra h
  have hle : cdist d (3 : Fin n) ≤ 1 := by omega
  rw [cdist_comm] at hle
  rcases (cdist_le_one_iff (3 : Fin n) d).1 hle with h3d | h31 | h31
  · exact h3 h3d.symm
  · have he : (3 : Fin n) - d = 1 := by
      apply Fin.ext
      rw [h31, val_one_eq (by omega)]
    have h' : (3 : Fin n) = 1 + d := (sub_eq_iff_eq_add).1 he
    have h31' : (3 : Fin n) = d + 1 := by rw [h']; abel
    have h3eq : (3 : Fin n) = 2 + 1 := (two_add_one_eq (n := n) (by omega : 4 ≤ n)).symm
    have : d + 1 = 2 + 1 := h31'.symm.trans h3eq
    exact h2 (add_right_cancel this)
  · have he : d - 3 = 1 := by
      apply Fin.ext
      rw [h31, val_one_eq (by omega)]
    have h' : d = 1 + 3 := (sub_eq_iff_eq_add).1 he
    have h13 : (1 : Fin n) + 3 = 4 := by
      rw [add_comm]
      exact three_add_one_eq (n := n) (by omega : 5 ≤ n)
    exact h4 (h'.trans h13)

lemma exists_common_R_zero {d : Fin n} (hn : 8 ≤ n) (hd : 2 ≤ cdist (0 : Fin n) d) :
    ∃ k : Fin n, 2 ≤ cdist (0 : Fin n) k ∧ 2 ≤ cdist d k := by
  by_cases h2 : d = 2
  · subst h2
    refine ⟨4, two_le_cdist_zero_four hn, ?_⟩
    rw [cdist_add_two_self_four hn]
  · by_cases h3 : d = 3
    · subst h3
      refine ⟨5, two_le_cdist_zero_five hn, ?_⟩
      rw [cdist_add_two_self_five hn]
    · by_cases h4 : d = 4
      · subst h4
        refine ⟨6, two_le_cdist_zero_six hn, ?_⟩
        rw [cdist_add_two_self_six hn]
      · exact ⟨3, two_le_cdist_zero_three hn, two_le_cdist_three_of_ne hn h2 h3 h4⟩

lemma exists_common_R_adj {d : Fin n} (hn : 8 ≤ n) {i j : Fin n}
    (hij : cdist i j = 1) :
    ∃ k : Fin n, 2 ≤ cdist i k ∧ 2 ≤ cdist j k ∧
      k ≠ (0 : Fin n) ∧ k ≠ d := by
  have hi3 : 2 ≤ cdist i (i + 3) := by
    rw [cdist_add_three_self (by omega)]
    norm_num
  have hi4 : 2 ≤ cdist i (i + 4) := by
    rw [cdist_add_four_self hn]
    norm_num
  have hi5 : 2 ≤ cdist i (i + 5) := two_le_cdist_add_five_self hn i
  have hkey := exists_avoid_three (a := (0 : Fin n)) (b := d)
    (c1 := i + 3) (c2 := i + 4) (c3 := i + 5)
    (add_three_ne_add_four hn i) (add_three_ne_add_five hn i)
    (add_four_ne_add_five hn i)
  obtain ⟨k, hkcase, hk0, hkd⟩ := hkey
  have hji := (cdist_eq_one_iff_shift (by omega) i j).1 hij
  rcases hji with hji | hji
  · -- j = i + 1
    have hj : j = i + 1 := by
      have h' := (sub_eq_iff_eq_add).1 hji
      rw [h']
      abel
    subst hj
    have hj3 : 2 ≤ cdist (i + 1) (i + 3) := by
      rw [cdist_add_one_add_three (n := n) (by omega : 6 ≤ n)]
    have hj4 : 2 ≤ cdist (i + 1) (i + 4) := by
      rw [cdist_add_one_add_four hn]
      norm_num
    have hj5 : 2 ≤ cdist (i + 1) (i + 5) := by
      rw [cdist_add_one_add_five hn]
      norm_num
    rcases hkcase with rfl | rfl | rfl
    · exact ⟨i + 3, hi3, hj3, hk0, hkd⟩
    · exact ⟨i + 4, hi4, hj4, hk0, hkd⟩
    · exact ⟨i + 5, hi5, hj5, hk0, hkd⟩
  · -- j = i - 1
    have hj : j = i - 1 := by
      have h' := (sub_eq_iff_eq_add).1 hji
      rw [h']
      abel
    subst hj
    have hj3 : 2 ≤ cdist (i - 1) (i + 3) := by
      rw [cdist_sub_one_add_three hn]
      norm_num
    have hj4 : 2 ≤ cdist (i - 1) (i + 4) := two_le_cdist_sub_one_add_four hn i
    have hj5 : 2 ≤ cdist (i - 1) (i + 5) := two_le_cdist_sub_one_add_five hn i
    rcases hkcase with rfl | rfl | rfl
    · exact ⟨i + 3, hi3, hj3, hk0, hkd⟩
    · exact ⟨i + 4, hi4, hj4, hk0, hkd⟩
    · exact ⟨i + 5, hi5, hj5, hk0, hkd⟩

/-! ## Distance computations in `H` -/

lemma H_edist_ll_one {d : Fin n} {i j : Fin n} (h : cdist i j = 1) :
    (H d).edist (Sum.inl i) (Sum.inl j) = 1 := by
  exact SimpleGraph.edist_eq_one_iff_adj.2
    (H_adj_ll_of ((cdist_eq_one_iff i j).1 h))

lemma H_edist_ll_two {d : Fin n} (hn : 8 ≤ n) {i j : Fin n} (h : cdist i j = 2) :
    (H d).edist (Sum.inl i) (Sum.inl j) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hik, hkj⟩ := exists_common_neighbor_of_cdist_two hn h
    exact edist_le_two (H_adj_ll_of hik) (H_adj_ll_of hkj)
  · rw [← CP_edist_ll_two hn h]
    exact CP_edist_le_H d _ _

lemma H_edist_ll_three {d : Fin n} (hn : 8 ≤ n) {i j : Fin n}
    (h : 3 ≤ cdist i j) (hne : s(Sum.inr i, Sum.inr j) ≠ eRR d) :
    (H d).edist (Sum.inl i) (Sum.inl j) = 3 := by
  refine le_antisymm ?_ ?_
  · have hr : (cycleGraph n)ᶜ.Adj i j := compl_adj_cdist.2 (by omega)
    exact edist_le_three (H_adj_lr_of rfl) (H_adj_rr_of hr hne) (H_adj_rl_of rfl)
  · rw [← CP_edist_ll_three hn h]
    exact CP_edist_le_H d _ _

lemma H_edist_lr_self {d : Fin n} {i : Fin n} :
    (H d).edist (Sum.inl i) (Sum.inr i) = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.2 (H_adj_lr_of rfl)

lemma H_edist_lr_two_adj {d : Fin n} (hn : 8 ≤ n) {i j : Fin n}
    (h : cdist i j = 1) (hij : i ≠ j) :
    (H d).edist (Sum.inl i) (Sum.inr j) = 2 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_two (H_adj_ll_of ((cdist_eq_one_iff i j).1 h)) (H_adj_lr_of rfl)
  · rw [← CP_edist_lr_two hn hij]
    exact CP_edist_le_H d _ _

lemma H_edist_lr_two_far {d : Fin n} (hn : 8 ≤ n) {i j : Fin n}
    (hij : i ≠ j) (hcd : 2 ≤ cdist i j)
    (hne : s(Sum.inr i, Sum.inr j) ≠ eRR d) :
    (H d).edist (Sum.inl i) (Sum.inr j) = 2 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_two (H_adj_lr_of rfl) (H_adj_rr_of (compl_adj_cdist.2 hcd) hne)
  · rw [← CP_edist_lr_two hn hij]
    exact CP_edist_le_H d _ _

lemma H_edist_rl_self {d : Fin n} {i : Fin n} :
    (H d).edist (Sum.inr i) (Sum.inl i) = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.2 (H_adj_rl_of rfl)

lemma H_edist_rl_two_adj {d : Fin n} (hn : 8 ≤ n) {i j : Fin n}
    (h : cdist i j = 1) (hij : i ≠ j) :
    (H d).edist (Sum.inr i) (Sum.inl j) = 2 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_two (H_adj_rl_of rfl) (H_adj_ll_of ((cdist_eq_one_iff i j).1 h))
  · have hcp : (CP n).edist (Sum.inr i) (Sum.inl j) = 2 := by
      rw [CP_edist_rl hn, if_neg hij]
    rw [← hcp]
    exact CP_edist_le_H d _ _

lemma H_edist_rl_two_far {d : Fin n} (hn : 8 ≤ n) {i j : Fin n}
    (hij : i ≠ j) (hcd : 2 ≤ cdist i j)
    (hne : s(Sum.inr i, Sum.inr j) ≠ eRR d) :
    (H d).edist (Sum.inr i) (Sum.inl j) = 2 := by
  refine le_antisymm ?_ ?_
  · exact edist_le_two (H_adj_rr_of (compl_adj_cdist.2 hcd) hne) (H_adj_rl_of rfl)
  · have hcp : (CP n).edist (Sum.inr i) (Sum.inl j) = 2 := by
      rw [CP_edist_rl hn, if_neg hij]
    rw [← hcp]
    exact CP_edist_le_H d _ _

lemma H_edist_rr_one {d : Fin n} {i j : Fin n}
    (hcd : 2 ≤ cdist i j) (hne : s(Sum.inr i, Sum.inr j) ≠ eRR d) :
    (H d).edist (Sum.inr i) (Sum.inr j) = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.2
    (H_adj_rr_of (compl_adj_cdist.2 hcd) hne)

lemma sym2_inr_inr_ne_eRR_of_left {d i k : Fin n}
    (hk0 : k ≠ (0 : Fin n)) (hkd : k ≠ d) :
    s(Sum.inr i, Sum.inr k) ≠ eRR d := by
  apply sym2_inr_inr_ne_eRR_of
  intro hh
  rcases hh with ⟨-, h⟩ | ⟨-, h⟩
  · exact hkd h
  · exact hk0 h

lemma sym2_inr_inr_ne_eRR_of_right {d k j : Fin n}
    (hk0 : k ≠ (0 : Fin n)) (hkd : k ≠ d) :
    s(Sum.inr k, Sum.inr j) ≠ eRR d := by
  apply sym2_inr_inr_ne_eRR_of
  intro hh
  rcases hh with ⟨h, -⟩ | ⟨h, -⟩
  · exact hk0 h
  · exact hkd h

lemma H_edist_rr_two_adj {d : Fin n} (hn : 8 ≤ n) {i j : Fin n}
    (hij : cdist i j = 1) :
    (H d).edist (Sum.inr i) (Sum.inr j) ≤ 2 := by
  obtain ⟨k, hik, hjk, hk0, hkd⟩ := exists_common_R_adj (d := d) hn hij
  refine edist_le_two
    (H_adj_rr_of (compl_adj_cdist.2 hik) (sym2_inr_inr_ne_eRR_of_left hk0 hkd))
    (H_adj_rr_of (compl_adj_cdist.2 (by rw [cdist_comm]; exact hjk)) (sym2_inr_inr_ne_eRR_of_right hk0 hkd))

lemma H_edist_rr_two_adj_eq {d : Fin n} (hn : 8 ≤ n) {i j : Fin n}
    (hij : cdist i j = 1) :
    (H d).edist (Sum.inr i) (Sum.inr j) = 2 := by
  refine le_antisymm (H_edist_rr_two_adj hn hij) ?_
  rw [← CP_edist_rr_two hn hij]
  exact CP_edist_le_H d _ _

lemma H_edist_rr_support_le_two {d : Fin n} (hn : 8 ≤ n)
    (hd : 2 ≤ cdist (0 : Fin n) d) :
    (H d).edist (Sum.inr (0 : Fin n)) (Sum.inr d) ≤ 2 := by
  have h0d : (0 : Fin n) ≠ d := by
    intro h
    rw [h, cdist_self] at hd
    omega
  obtain ⟨k, hk0, hkd⟩ := exists_common_R_zero hn hd
  have hkd' : k ≠ d := by
    intro h
    rw [h] at hkd
    rw [cdist_self] at hkd
    omega
  have hk0' : k ≠ (0 : Fin n) := by
    intro h
    rw [h] at hk0
    rw [cdist_self] at hk0
    omega
  refine edist_le_two
    (H_adj_rr_of (compl_adj_cdist.2 hk0) (sym2_r0_rk_ne_eRR h0d hkd'))
    (H_adj_rr_of (compl_adj_cdist.2 (by rw [cdist_comm]; exact hkd)) (sym2_rk_rd_ne_eRR h0d hk0'))

lemma H_edist_rr_support_rev_le_two {d : Fin n} (hn : 8 ≤ n)
    (hd : 2 ≤ cdist (0 : Fin n) d) :
    (H d).edist (Sum.inr d) (Sum.inr (0 : Fin n)) ≤ 2 := by
  rw [SimpleGraph.edist_comm]
  exact H_edist_rr_support_le_two hn hd

/-! ## Pointwise weight inequality -/

lemma weight_drop {d : Fin n} (hn : 8 ≤ n) (hd : 2 ≤ cdist (0 : Fin n) d) :
    ∀ x y : Fin n ⊕ Fin n,
      weight ((CP n).edist x y) - dd d x y ≤ weight ((H d).edist x y) := by
  have h0d : (0 : Fin n) ≠ d := by
    intro h
    rw [h, cdist_self] at hd
    omega
  intro x y
  rcases x with i | i <;> rcases y with j | j
  · -- left-left
    by_cases hij : i = j
    · subst hij
      have hii1 : ¬ (i = (0 : Fin n) ∧ i = d) := by
        rintro ⟨h1, h2⟩
        exact h0d (h1.symm.trans h2)
      have hii2 : ¬ (i = d ∧ i = (0 : Fin n)) := by
        rintro ⟨h1, h2⟩
        exact h0d (h2.symm.trans h1)
      simp [dd, hii1, hii2]
    · by_cases hS : (i = 0 ∧ j = d) ∨ (i = d ∧ j = 0)
      · rcases hS with ⟨hi0, hjd⟩ | ⟨hid, hj0⟩
        · subst i
          subst j
          by_cases h3 : 3 ≤ cdist (0 : Fin n) d
          · rw [CP_edist_ll_three hn h3]
            have hdd : dd d (Sum.inl (0 : Fin n)) (Sum.inl d) = 1/8 := by
              simp [dd, h0d, h3]
            rw [hdd, weight_three]
            norm_num
            exact weight_nonneg _
          · have h2 : cdist (0 : Fin n) d = 2 := by omega
            have hdd : dd d (Sum.inl (0 : Fin n)) (Sum.inl d) = 0 := by
              simp [dd, h0d]
              omega
            rw [CP_edist_ll_two hn h2, hdd, H_edist_ll_two (d := d) hn h2]
            simp
        · subst i
          subst j
          by_cases h3 : 3 ≤ cdist (0 : Fin n) d
          · have h3' : 3 ≤ cdist d (0 : Fin n) := by rwa [cdist_comm]
            rw [CP_edist_ll_three hn h3']
            have hdd : dd d (Sum.inl d) (Sum.inl (0 : Fin n)) = 1/8 := by
              simp [dd, h0d, h3]
            rw [hdd, weight_three]
            norm_num
            exact weight_nonneg _
          · have h2 : cdist d (0 : Fin n) = 2 := by
              rw [cdist_comm]
              omega
            have h2' : cdist (0 : Fin n) d = 2 := by omega
            have hdd : dd d (Sum.inl d) (Sum.inl (0 : Fin n)) = 0 := by
              simp [dd, h0d]
              omega
            rw [CP_edist_ll_two hn h2, hdd, H_edist_ll_two (d := d) hn h2]
            simp
      · have h1 : ¬ (i = 0 ∧ j = d) := fun hh => hS (Or.inl hh)
        have h2 : ¬ (i = d ∧ j = 0) := fun hh => hS (Or.inr hh)
        have hdd : dd d (Sum.inl i) (Sum.inl j) = 0 := by simp [dd, h1, h2]
        have hpos : 0 < cdist i j := cdist_pos hij
        by_cases h1c : cdist i j = 1
        · rw [CP_edist_ll_one hn h1c, hdd, H_edist_ll_one (d := d) h1c]
          simp
        · by_cases h2c : cdist i j = 2
          · rw [CP_edist_ll_two hn h2c, hdd, H_edist_ll_two (d := d) hn h2c]
            simp
          · have h3c : 3 ≤ cdist i j := by omega
            have hne : s(Sum.inr i, Sum.inr j) ≠ eRR d := sym2_inr_inr_ne_eRR_of hS
            rw [CP_edist_ll_three hn h3c, hdd, H_edist_ll_three (d := d) hn h3c hne]
            simp
  · -- left-right
    by_cases hij : i = j
    · subst hij
      have hii1 : ¬ (i = (0 : Fin n) ∧ i = d) := by
        rintro ⟨h1, h2⟩
        exact h0d (h1.symm.trans h2)
      have hii2 : ¬ (i = d ∧ i = (0 : Fin n)) := by
        rintro ⟨h1, h2⟩
        exact h0d (h2.symm.trans h1)
      have hdd : dd d (Sum.inl i) (Sum.inr i) = 0 := by simp [dd, hii1, hii2]
      rw [CP_edist_lr hn, if_pos rfl, hdd, H_edist_lr_self (d := d)]
      simp
    · by_cases hA : i = 0 ∧ j = d
      · rcases hA with ⟨hi0, hjd⟩
        subst i
        subst j
        have hdd : dd d (Sum.inl (0 : Fin n)) (Sum.inr d) = 1/4 := by
          simp [dd, h0d]
        rw [CP_edist_lr_two hn hij, hdd, weight_two]
        norm_num
        exact weight_nonneg _
      · by_cases hB : i = d ∧ j = 0
        · rcases hB with ⟨hid, hj0⟩
          subst i
          subst j
          have hdd : dd d (Sum.inl d) (Sum.inr (0 : Fin n)) = 1/4 := by
            simp [dd, h0d]
          rw [CP_edist_lr_two hn hij, hdd, weight_two]
          norm_num
          exact weight_nonneg _
        · have hne : s(Sum.inr i, Sum.inr j) ≠ eRR d := by
            apply sym2_inr_inr_ne_eRR_of
            intro hh
            rcases hh with hh | hh
            · exact hA hh
            · exact hB hh
          have hdd : dd d (Sum.inl i) (Sum.inr j) = 0 := by
            simp [dd, hA, hB]
          have hpos : 0 < cdist i j := cdist_pos hij
          by_cases h1c : cdist i j = 1
          · rw [CP_edist_lr_two hn hij, hdd, H_edist_lr_two_adj (d := d) hn h1c hij]
            simp
          · have hcd : 2 ≤ cdist i j := by omega
            rw [CP_edist_lr_two hn hij, hdd,
              H_edist_lr_two_far (d := d) hn hij hcd hne]
            simp
  · -- right-left
    by_cases hij : i = j
    · subst hij
      have hii1 : ¬ (i = (0 : Fin n) ∧ i = d) := by
        rintro ⟨h1, h2⟩
        exact h0d (h1.symm.trans h2)
      have hii2 : ¬ (i = d ∧ i = (0 : Fin n)) := by
        rintro ⟨h1, h2⟩
        exact h0d (h2.symm.trans h1)
      have hdd : dd d (Sum.inr i) (Sum.inl i) = 0 := by simp [dd, hii1, hii2]
      rw [CP_edist_rl hn, if_pos rfl, hdd, H_edist_rl_self (d := d)]
      simp
    · by_cases hA : i = 0 ∧ j = d
      · rcases hA with ⟨hi0, hjd⟩
        subst i
        subst j
        have hdd : dd d (Sum.inr (0 : Fin n)) (Sum.inl d) = 1/4 := by
          simp [dd, h0d]
        rw [CP_edist_rl hn, if_neg hij, hdd, weight_two]
        norm_num
        exact weight_nonneg _
      · by_cases hB : i = d ∧ j = 0
        · rcases hB with ⟨hid, hj0⟩
          subst i
          subst j
          have hdd : dd d (Sum.inr d) (Sum.inl (0 : Fin n)) = 1/4 := by
            simp [dd, h0d]
          rw [CP_edist_rl hn, if_neg hij, hdd, weight_two]
          norm_num
          exact weight_nonneg _
        · have hne : s(Sum.inr i, Sum.inr j) ≠ eRR d := by
            apply sym2_inr_inr_ne_eRR_of
            intro hh
            rcases hh with hh | hh
            · exact hA hh
            · exact hB hh
          have hdd : dd d (Sum.inr i) (Sum.inl j) = 0 := by
            simp [dd, hA, hB]
          have hpos : 0 < cdist i j := cdist_pos hij
          by_cases h1c : cdist i j = 1
          · have hcp : (CP n).edist (Sum.inr i) (Sum.inl j) = 2 := by
              rw [CP_edist_rl hn, if_neg hij]
            rw [hcp, hdd, H_edist_rl_two_adj (d := d) hn h1c hij]
            simp
          · have hcd : 2 ≤ cdist i j := by omega
            have hcp : (CP n).edist (Sum.inr i) (Sum.inl j) = 2 := by
              rw [CP_edist_rl hn, if_neg hij]
            rw [hcp, hdd, H_edist_rl_two_far (d := d) hn hij hcd hne]
            simp
  · -- right-right
    by_cases hij : i = j
    · subst hij
      have hii1 : ¬ (i = (0 : Fin n) ∧ i = d) := by
        rintro ⟨h1, h2⟩
        exact h0d (h1.symm.trans h2)
      have hii2 : ¬ (i = d ∧ i = (0 : Fin n)) := by
        rintro ⟨h1, h2⟩
        exact h0d (h2.symm.trans h1)
      simp [dd, hii1, hii2]
    · by_cases hA : i = 0 ∧ j = d
      · rcases hA with ⟨hi0, hjd⟩
        subst i
        subst j
        have hdd : dd d (Sum.inr (0 : Fin n)) (Sum.inr d) = 1/4 := by
          simp [dd, h0d]
        rw [CP_edist_rr_one hn hd, hdd, weight_one]
        have hle := H_edist_rr_support_le_two (d := d) hn hd
        have hw : (1/4 : ℚ) ≤ weight ((H d).edist (Sum.inr (0 : Fin n)) (Sum.inr d)) := by
          have := weight_le_weight hle
          simpa [weight_two] using this
        norm_num
        exact hw
      · by_cases hB : i = d ∧ j = 0
        · rcases hB with ⟨hid, hj0⟩
          subst i
          subst j
          have hdd : dd d (Sum.inr d) (Sum.inr (0 : Fin n)) = 1/4 := by
            simp [dd, h0d]
          have hd' : 2 ≤ cdist d (0 : Fin n) := by rwa [cdist_comm]
          have hcp : (CP n).edist (Sum.inr d) (Sum.inr (0 : Fin n)) = 1 :=
            CP_edist_rr_one hn hd'
          rw [hcp, hdd, weight_one]
          have hle := H_edist_rr_support_rev_le_two (d := d) hn hd
          have hw : (1/4 : ℚ) ≤ weight ((H d).edist (Sum.inr d) (Sum.inr (0 : Fin n))) := by
            have := weight_le_weight hle
            simpa [weight_two] using this
          norm_num
          exact hw
        · have hne : s(Sum.inr i, Sum.inr j) ≠ eRR d := by
            apply sym2_inr_inr_ne_eRR_of
            intro hh
            rcases hh with hh | hh
            · exact hA hh
            · exact hB hh
          have hdd : dd d (Sum.inr i) (Sum.inr j) = 0 := by
            simp [dd, hA, hB]
          have hpos : 0 < cdist i j := cdist_pos hij
          by_cases h1c : cdist i j = 1
          · rw [CP_edist_rr_two hn h1c, hdd, H_edist_rr_two_adj_eq (d := d) hn h1c]
            simp
          · have hcd : 2 ≤ cdist i j := by omega
            rw [CP_edist_rr_one hn hcd, hdd, H_edist_rr_one (d := d) hcd hne]
            simp

/-! ## Summing the pointwise inequality -/

lemma closeness_H_ge {d : Fin n} (hn : 8 ≤ n) (hd : 2 ≤ cdist (0 : Fin n) d) :
    closeness (H d) ≥ closeness (CP n) - 2 := by
  have hpoint := weight_drop (d := d) hn hd
  have hge : (∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
        (weight ((CP n).edist x y) - dd d x y)) ≤
      ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
        weight ((H d).edist x y) := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    exact hpoint x y
  have hsplit : (∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
        (weight ((CP n).edist x y) - dd d x y)) =
      (∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
        weight ((CP n).edist x y)) -
      (∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, dd d x y) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_sub_distrib]
  calc closeness (H d)
      = ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
          weight ((H d).edist x y) := rfl
    _ ≥ ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
          (weight ((CP n).edist x y) - dd d x y) := hge
    _ = closeness (CP n) -
          ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, dd d x y := by
        rw [hsplit]
        rfl
    _ ≥ closeness (CP n) - 2 := by
        have hδ := sum_delta_le (d := d) hd
        linarith

lemma drop_compl {n : ℕ} [NeZero n] (hn : 8 ≤ n) (d : Fin n)
    (hd : 2 ≤ cdist (0 : Fin n) d) :
    closeness ((CP n).deleteEdges {s(Sum.inr (0 : Fin n), Sum.inr d)}) ≥
      closeness (CP n) - 2 := by
  simpa [H, eRR] using closeness_H_ge (d := d) hn hd

end Dangalchev2026


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace Dangalchev2026
open SimpleGraph

/-- The deleted edge `L 0 -- L 1` as an element of `Sym2`. -/
abbrev e01 (n : ℕ) [NeZero n] : Sym2 (Fin n ⊕ Fin n) :=
  s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n))

/-- `CP n` with the cycle edge `L 0 -- L 1` deleted. -/
abbrev Hcyc (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) :=
  (CP n).deleteEdges {e01 n}

variable {n : ℕ} [NeZero n]

/-! ## Adjacency in `H` -/

lemma H_adj_ll {i j : Fin n} :
    (Hcyc n).Adj (Sum.inl i) (Sum.inl j) ↔
      (cycleGraph n).Adj i j ∧ (s(Sum.inl i, Sum.inl j) : Sym2 (Fin n ⊕ Fin n)) ≠ e01 n := by
  rw [Hcyc, deleteEdges_adj, CP_adj_ll]
  simp

lemma H_adj_lr {i j : Fin n} : (Hcyc n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  rw [Hcyc, deleteEdges_adj, CP_adj_lr]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h
    refine ⟨h, ?_⟩
    rw [Set.mem_singleton_iff]
    subst h
    simp [e01]

lemma H_adj_rl {i j : Fin n} : (Hcyc n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by
  rw [Hcyc, deleteEdges_adj, CP_adj_rl]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h
    refine ⟨h, ?_⟩
    rw [Set.mem_singleton_iff]
    subst h
    simp [e01]

lemma H_adj_rr {i j : Fin n} : (Hcyc n).Adj (Sum.inr i) (Sum.inr j) ↔ (cycleGraph n)ᶜ.Adj i j := by
  rw [Hcyc, deleteEdges_adj, CP_adj_rr]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h
    refine ⟨h, ?_⟩
    rw [Set.mem_singleton_iff]
    simp [e01]

/-! ## Concrete inequalities between small elements of `Fin n` -/

lemma fin_ne_of_val {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun hh => h (congrArg Fin.val hh)

lemma f0_1 (hn : 8 ≤ n) : (0 : Fin n) ≠ 1 := by
  apply fin_ne_of_val; rw [Fin.val_zero, val_one_eq (by omega)]; omega
lemma f0_2 (hn : 8 ≤ n) : (0 : Fin n) ≠ 2 := by
  apply fin_ne_of_val; rw [Fin.val_zero, val_two_eq (by omega)]; omega
lemma f0_m1 (hn : 8 ≤ n) : (0 : Fin n) ≠ -1 := by
  apply fin_ne_of_val; rw [Fin.val_zero, val_neg_one (by omega)]; omega
lemma f1_0 (hn : 8 ≤ n) : (1 : Fin n) ≠ 0 := (f0_1 hn).symm
lemma f1_2 (hn : 8 ≤ n) : (1 : Fin n) ≠ 2 := by
  apply fin_ne_of_val; rw [val_one_eq (by omega), val_two_eq (by omega)]; omega
lemma f1_m1 (hn : 8 ≤ n) : (1 : Fin n) ≠ -1 := one_ne_neg_one_fin (by omega)
lemma f2_0 (hn : 8 ≤ n) : (2 : Fin n) ≠ 0 := (f0_2 hn).symm
lemma f2_1 (hn : 8 ≤ n) : (2 : Fin n) ≠ 1 := (f1_2 hn).symm
lemma f2_m1 (hn : 8 ≤ n) : (2 : Fin n) ≠ -1 := by
  apply fin_ne_of_val; rw [val_two_eq (by omega), val_neg_one (by omega)]; omega
lemma fm1_0 (hn : 8 ≤ n) : (-1 : Fin n) ≠ 0 := (f0_m1 hn).symm
lemma fm1_1 (hn : 8 ≤ n) : (-1 : Fin n) ≠ 1 := (f1_m1 hn).symm
lemma fm1_2 (hn : 8 ≤ n) : (-1 : Fin n) ≠ 2 := (f2_m1 hn).symm

lemma sum_inl_ne {a b : Fin n} (h : a ≠ b) :
    (Sum.inl a : Fin n ⊕ Fin n) ≠ Sum.inl b :=
  fun hh => h (Sum.inl.inj hh)

lemma sum_inr_ne {a b : Fin n} (h : a ≠ b) :
    (Sum.inr a : Fin n ⊕ Fin n) ≠ Sum.inr b :=
  fun hh => h (Sum.inr.inj hh)

/-! ## Small arithmetic in `Fin n` -/

lemma neg_one_add_two (hn : 3 ≤ n) : (-1 : Fin n) + 2 = 1 := by
  rw [← one_add_one_eq hn]; abel_nf

lemma one_sub_two (hn : 3 ≤ n) : (1 : Fin n) - 2 = -1 := by
  rw [← one_add_one_eq hn]; abel_nf

lemma neg_two_add (hn : 3 ≤ n) (i : Fin n) : (-2 : Fin n) + i = i - 2 := by
  rw [← one_add_one_eq hn]; abel_nf

lemma eq_add_two_of_sub_eq_two {i j : Fin n} (h : j - i = 2) :
    j = i + 2 := by
  have := (sub_eq_iff_eq_add).1 h
  rwa [add_comm] at this

lemma eq_sub_two_of_sub_eq_neg_two (hn : 3 ≤ n) {i j : Fin n} (h : j - i = -2) :
    j = i - 2 := by
  have h' := (sub_eq_iff_eq_add).1 h
  rwa [neg_two_add hn] at h'

/-! ## Edge avoidance for the two directions of a length-2 path -/

lemma ll_edge_self_succ_ne (hn : 8 ≤ n) {i : Fin n} (hi : i ≠ (0 : Fin n)) :
    (s(Sum.inl i, Sum.inl (i + 1)) : Sym2 (Fin n ⊕ Fin n)) ≠ e01 n := by
  intro h
  rw [e01, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hi (Sum.inl.inj h1)
  · have hi1 : i = 1 := Sum.inl.inj h1
    have hz : i + 1 = 0 := Sum.inl.inj h2
    rw [hi1, one_add_one_eq (by omega : 3 ≤ n)] at hz
    exact f2_0 hn hz

lemma ll_edge_succ_succ_ne (hn : 8 ≤ n) {i : Fin n} (hi : i ≠ (-1 : Fin n)) :
    (s(Sum.inl (i + 1), Sum.inl (i + 2)) : Sym2 (Fin n ⊕ Fin n)) ≠ e01 n := by
  intro h
  rw [e01, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hz : i + 1 = 0 := Sum.inl.inj h1
    exact hi (eq_neg_of_add_eq_zero_left hz)
  · have hone : i + 1 = 1 := Sum.inl.inj h1
    have hi0 : i = 0 := add_right_cancel (a := i) (b := 1) (c := 0) (by simpa using hone)
    have hz : i + 2 = 0 := Sum.inl.inj h2
    rw [hi0, zero_add] at hz
    exact f2_0 hn hz

lemma ll_edge_self_pred_ne (hn : 8 ≤ n) {i : Fin n} (hi : i ≠ (1 : Fin n)) :
    (s(Sum.inl i, Sum.inl (i - 1)) : Sym2 (Fin n ⊕ Fin n)) ≠ e01 n := by
  intro h
  rw [e01, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hi0 : i = 0 := Sum.inl.inj h1
    have hcalc : i - 1 = 1 := Sum.inl.inj h2
    rw [hi0, zero_sub] at hcalc
    exact fm1_1 hn hcalc
  · exact hi (Sum.inl.inj h1)

lemma ll_edge_pred_pred_ne (hn : 8 ≤ n) {i : Fin n} (hi : i ≠ (2 : Fin n)) :
    (s(Sum.inl (i - 1), Sum.inl (i - 2)) : Sym2 (Fin n ⊕ Fin n)) ≠ e01 n := by
  intro h
  rw [e01, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hz : i - 1 = 0 := Sum.inl.inj h1
    have hcalc : i - 2 = 1 := Sum.inl.inj h2
    have hi1 : i = 1 := sub_eq_zero.mp hz
    rw [hi1, one_sub_two (by omega : 3 ≤ n)] at hcalc
    exact fm1_1 hn hcalc
  · have hone : i - 1 = 1 := Sum.inl.inj h1
    have hi2 : i = 2 := by
      have := (sub_eq_iff_eq_add).1 hone
      rwa [one_add_one_eq (by omega : 3 ≤ n)] at this
    exact hi hi2

lemma ll_edge_ne_of_not_support {i j : Fin n}
    (h : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    (s(Sum.inl i, Sum.inl j) : Sym2 (Fin n ⊕ Fin n)) ≠ e01 n := by
  intro hh
  rw [e01, Sym2.eq_iff] at hh
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h (Or.inl ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
  · exact h (Or.inr ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)

/-! ## The pointwise drop `δ` -/

/-- The total drop charged to each ordered pair. -/
def deltaH (x y : Fin n ⊕ Fin n) : ℚ :=
  (if x = Sum.inl (0 : Fin n) ∧ y = Sum.inl (1 : Fin n) then (7/16 : ℚ) else 0) +
  (if x = Sum.inl (1 : Fin n) ∧ y = Sum.inl (0 : Fin n) then (7/16 : ℚ) else 0) +
  (if x = Sum.inl (0 : Fin n) ∧ y = Sum.inl (2 : Fin n) then (1/8 : ℚ) else 0) +
  (if x = Sum.inl (2 : Fin n) ∧ y = Sum.inl (0 : Fin n) then (1/8 : ℚ) else 0) +
  (if x = Sum.inl (1 : Fin n) ∧ y = Sum.inl (-1 : Fin n) then (1/8 : ℚ) else 0) +
  (if x = Sum.inl (-1 : Fin n) ∧ y = Sum.inl (1 : Fin n) then (1/8 : ℚ) else 0) +
  (if x = Sum.inl (0 : Fin n) ∧ y = Sum.inr (1 : Fin n) then (1/8 : ℚ) else 0) +
  (if x = Sum.inr (1 : Fin n) ∧ y = Sum.inl (0 : Fin n) then (1/8 : ℚ) else 0) +
  (if x = Sum.inl (1 : Fin n) ∧ y = Sum.inr (0 : Fin n) then (1/8 : ℚ) else 0) +
  (if x = Sum.inr (0 : Fin n) ∧ y = Sum.inl (1 : Fin n) then (1/8 : ℚ) else 0)

lemma deltaH_nonneg (x y : Fin n ⊕ Fin n) : 0 ≤ deltaH x y := by
  unfold deltaH
  split_ifs <;> norm_num

lemma deltaH_rr (i j : Fin n) : deltaH (Sum.inr i) (Sum.inr j) = 0 := by
  simp [deltaH]

lemma sum_deltaH (hn : 8 ≤ n) :
    ∑ x, ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, deltaH x y = 15 / 8 := by
  simp only [deltaH, Finset.sum_add_distrib]
  rw [sum_delta_pair (Sum.inl (0 : Fin n)) (Sum.inl (1 : Fin n)) (sum_inl_ne (f0_1 hn)) (7/16),
      sum_delta_pair (Sum.inl (1 : Fin n)) (Sum.inl (0 : Fin n)) (sum_inl_ne (f1_0 hn)) (7/16),
      sum_delta_pair (Sum.inl (0 : Fin n)) (Sum.inl (2 : Fin n)) (sum_inl_ne (f0_2 hn)) (1/8),
      sum_delta_pair (Sum.inl (2 : Fin n)) (Sum.inl (0 : Fin n)) (sum_inl_ne (f2_0 hn)) (1/8),
      sum_delta_pair (Sum.inl (1 : Fin n)) (Sum.inl (-1 : Fin n)) (sum_inl_ne (f1_m1 hn)) (1/8),
      sum_delta_pair (Sum.inl (-1 : Fin n)) (Sum.inl (1 : Fin n)) (sum_inl_ne (fm1_1 hn)) (1/8),
      sum_delta_pair (Sum.inl (0 : Fin n)) (Sum.inr (1 : Fin n)) (by simp) (1/8),
      sum_delta_pair (Sum.inr (1 : Fin n)) (Sum.inl (0 : Fin n)) (by simp) (1/8),
      sum_delta_pair (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n)) (by simp) (1/8),
      sum_delta_pair (Sum.inr (0 : Fin n)) (Sum.inl (1 : Fin n)) (by simp) (1/8)]
  norm_num

/-- Values of `deltaH` at the exceptional ordered pairs. -/
lemma deltaH_l0_l1 (hn : 8 ≤ n) : deltaH (Sum.inl (0 : Fin n)) (Sum.inl (1 : Fin n)) = 7/16 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_l1_l0 (hn : 8 ≤ n) : deltaH (Sum.inl (1 : Fin n)) (Sum.inl (0 : Fin n)) = 7/16 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_l0_l2 (hn : 8 ≤ n) : deltaH (Sum.inl (0 : Fin n)) (Sum.inl (2 : Fin n)) = 1/8 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_l2_l0 (hn : 8 ≤ n) : deltaH (Sum.inl (2 : Fin n)) (Sum.inl (0 : Fin n)) = 1/8 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_l1_lneg1 (hn : 8 ≤ n) : deltaH (Sum.inl (1 : Fin n)) (Sum.inl (-1 : Fin n)) = 1/8 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_lneg1_l1 (hn : 8 ≤ n) : deltaH (Sum.inl (-1 : Fin n)) (Sum.inl (1 : Fin n)) = 1/8 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_l0_r1 (hn : 8 ≤ n) : deltaH (Sum.inl (0 : Fin n)) (Sum.inr (1 : Fin n)) = 1/8 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_r1_l0 (hn : 8 ≤ n) : deltaH (Sum.inr (1 : Fin n)) (Sum.inl (0 : Fin n)) = 1/8 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_l1_r0 (hn : 8 ≤ n) : deltaH (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n)) = 1/8 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]
lemma deltaH_r0_l1 (hn : 8 ≤ n) : deltaH (Sum.inr (0 : Fin n)) (Sum.inl (1 : Fin n)) = 1/8 := by
  simp [deltaH, f0_1 hn, f0_2 hn, f0_m1 hn, f1_0 hn, f1_2 hn, f1_m1 hn, f2_0 hn, f2_1 hn, f2_m1 hn, fm1_0 hn, fm1_1 hn, fm1_2 hn]

/-! ## Monotonicity of `weight` -/

lemma weight_antitone : Antitone (weight : ℕ∞ → ℚ) := by
  intro d e hde
  by_cases he : e = ⊤
  · unfold weight
    rw [if_pos he]
    split_ifs <;> positivity
  · have hd : d ≠ ⊤ := by
      intro hd
      exact he (WithTop.top_le_iff.mp (hd ▸ hde))
    simp only [weight, if_neg he, if_neg hd]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (ENat.toNat_le_toNat hde he)

/-! ## Adjacency helpers -/

lemma H_adj_lr_self (i : Fin n) : (Hcyc n).Adj (Sum.inl i) (Sum.inr i) := H_adj_lr.2 rfl
lemma H_adj_rl_self (i : Fin n) : (Hcyc n).Adj (Sum.inr i) (Sum.inl i) := H_adj_rl.2 rfl
lemma H_adj_rr_far {i j : Fin n} (h : 2 ≤ cdist i j) : (Hcyc n).Adj (Sum.inr i) (Sum.inr j) :=
  H_adj_rr.2 (compl_adj_cdist.2 h)

lemma cdist_self_succ (hn : 3 ≤ n) (i : Fin n) : cdist i (i + 1) = 1 := by
  rw [cdist_eq_one_iff_shift hn i (i + 1)]
  left; abel_nf

lemma cdist_succ_succ (hn : 3 ≤ n) (i : Fin n) : cdist (i + 1) (i + 2) = 1 := by
  rw [cdist_eq_one_iff_shift hn (i + 1) (i + 2)]
  left
  rw [← one_add_one_eq hn]
  abel_nf

lemma cdist_self_pred (hn : 3 ≤ n) (i : Fin n) : cdist i (i - 1) = 1 := by
  rw [cdist_eq_one_iff_shift hn i (i - 1)]
  right; abel_nf

lemma cdist_pred_pred (hn : 3 ≤ n) (i : Fin n) : cdist (i - 1) (i - 2) = 1 := by
  rw [cdist_eq_one_iff_shift hn (i - 1) (i - 2)]
  right
  rw [← one_add_one_eq hn]
  abel_nf

lemma cycle_adj_self_succ (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).Adj i (i + 1) :=
  (cdist_eq_one_iff i (i + 1)).1 (cdist_self_succ hn i)
lemma cycle_adj_succ_succ (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).Adj (i + 1) (i + 2) :=
  (cdist_eq_one_iff _ _).1 (cdist_succ_succ hn i)
lemma cycle_adj_self_pred (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).Adj i (i - 1) :=
  (cdist_eq_one_iff i (i - 1)).1 (cdist_self_pred hn i)
lemma cycle_adj_pred_pred (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).Adj (i - 1) (i - 2) :=
  (cdist_eq_one_iff _ _).1 (cdist_pred_pred hn i)

/-! ## Explicit short paths in `H` for the exceptional pairs -/

lemma cdist_zero_two (hn : 8 ≤ n) : cdist (0 : Fin n) (2 : Fin n) = 2 :=
  (cdist_zero_eq_two_iff (by omega) 2).2 (Or.inl rfl)

lemma cdist_zero_three' (hn : 8 ≤ n) : cdist (0 : Fin n) (3 : Fin n) = 3 :=
  cdist_zero_three (by omega)

lemma cdist_three_one (hn : 8 ≤ n) : cdist (3 : Fin n) (1 : Fin n) = 2 := by
  rw [cdist_comm]; exact cdist_one_three (by omega)

lemma cdist_one_neg_one (hn : 8 ≤ n) : cdist (1 : Fin n) (-1 : Fin n) = 2 := by
  rw [cdist_eq_two_iff_shift (by omega) 1 (-1)]
  right
  rw [← one_add_one_eq (by omega : 3 ≤ n)]
  abel_nf

lemma H_edist_l0_l1_le_four (hn : 8 ≤ n) :
    (Hcyc n).edist (Sum.inl (0 : Fin n)) (Sum.inl (1 : Fin n)) ≤ 4 := by
  refine edist_le_four (H := Hcyc n) (x := Sum.inl (0 : Fin n)) (y := Sum.inr (0 : Fin n))
    (z := Sum.inr (3 : Fin n)) (w := Sum.inr (1 : Fin n)) (t := Sum.inl (1 : Fin n))
    (H_adj_lr_self 0) ?_ ?_ (H_adj_rl_self 1)
  · exact H_adj_rr_far (by rw [cdist_zero_three' hn]; norm_num)
  · exact H_adj_rr_far (by rw [cdist_three_one hn])

lemma H_edist_l0_l2_le_three (hn : 8 ≤ n) :
    (Hcyc n).edist (Sum.inl (0 : Fin n)) (Sum.inl (2 : Fin n)) ≤ 3 := by
  refine edist_le_three (H := Hcyc n) (x := Sum.inl (0 : Fin n)) (y := Sum.inr (0 : Fin n))
    (z := Sum.inr (2 : Fin n)) (w := Sum.inl (2 : Fin n))
    (H_adj_lr_self 0) ?_ (H_adj_rl_self 2)
  exact H_adj_rr_far (by rw [cdist_zero_two hn])

lemma H_edist_l1_lneg1_le_three (hn : 8 ≤ n) :
    (Hcyc n).edist (Sum.inl (1 : Fin n)) (Sum.inl (-1 : Fin n)) ≤ 3 := by
  refine edist_le_three (H := Hcyc n) (x := Sum.inl (1 : Fin n)) (y := Sum.inr (1 : Fin n))
    (z := Sum.inr (-1 : Fin n)) (w := Sum.inl (-1 : Fin n))
    (H_adj_lr_self 1) ?_ (H_adj_rl_self (-1))
  exact H_adj_rr_far (by rw [cdist_one_neg_one hn])

lemma H_edist_l0_r1_le_three (hn : 8 ≤ n) :
    (Hcyc n).edist (Sum.inl (0 : Fin n)) (Sum.inr (1 : Fin n)) ≤ 3 := by
  refine edist_le_three (H := Hcyc n) (x := Sum.inl (0 : Fin n)) (y := Sum.inr (0 : Fin n))
    (z := Sum.inr (3 : Fin n)) (w := Sum.inr (1 : Fin n))
    (H_adj_lr_self 0) ?_ ?_
  · exact H_adj_rr_far (by rw [cdist_zero_three' hn]; norm_num)
  · exact H_adj_rr_far (by rw [cdist_three_one hn])

lemma H_edist_l1_r0_le_three (hn : 8 ≤ n) :
    (Hcyc n).edist (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n)) ≤ 3 := by
  refine edist_le_three (H := Hcyc n) (x := Sum.inl (1 : Fin n)) (y := Sum.inr (1 : Fin n))
    (z := Sum.inr (3 : Fin n)) (w := Sum.inr (0 : Fin n))
    (H_adj_lr_self 1) ?_ ?_
  · exact H_adj_rr_far (by rw [cdist_one_three (by omega)])
  · exact H_adj_rr_far (by rw [cdist_comm, cdist_zero_three' hn]; norm_num)

/-! ## The four vertex-type cases of the pointwise inequality -/

lemma weight_le_H_ll (hn : 8 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    weight ((CP n).edist (Sum.inl i) (Sum.inl j)) - deltaH (Sum.inl i) (Sum.inl j) ≤
      weight ((Hcyc n).edist (Sum.inl i) (Sum.inl j)) := by
  have hcases : cdist i j = 0 ∨ cdist i j = 1 ∨ cdist i j = 2 ∨ 3 ≤ cdist i j := by
    have := Nat.zero_le (cdist i j); omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact absurd ((cdist_eq_zero_iff i j).1 h0) hij
  · -- `cdist = 1`
    by_cases hsup : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    · rcases hsup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hCP : (CP n).edist (Sum.inl (0 : Fin n)) (Sum.inl (1 : Fin n)) = 1 :=
          CP_edist_ll_one hn h1
        rw [hCP, deltaH_l0_l1 hn, weight_one]
        have hw : (1/16 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl (0 : Fin n)) (Sum.inl (1 : Fin n))) := by
          have := weight_antitone (H_edist_l0_l1_le_four hn)
          rwa [weight_four] at this
        linarith
      · have hCP : (CP n).edist (Sum.inl (1 : Fin n)) (Sum.inl (0 : Fin n)) = 1 :=
          CP_edist_ll_one hn h1
        rw [hCP, deltaH_l1_l0 hn, weight_one]
        have hw : (1/16 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl (1 : Fin n)) (Sum.inl (0 : Fin n))) := by
          rw [SimpleGraph.edist_comm]
          have := weight_antitone (H_edist_l0_l1_le_four hn)
          rwa [weight_four] at this
        linarith
    · have hAdj : (Hcyc n).Adj (Sum.inl i) (Sum.inl j) :=
        H_adj_ll.2 ⟨(cdist_eq_one_iff i j).1 h1, ll_edge_ne_of_not_support hsup⟩
      have hHe : (Hcyc n).edist (Sum.inl i) (Sum.inl j) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.2 hAdj
      have hCP : (CP n).edist (Sum.inl i) (Sum.inl j) = 1 := CP_edist_ll_one hn h1
      rw [hCP, hHe, weight_one]
      have hd := deltaH_nonneg (Sum.inl i) (Sum.inl j)
      linarith
  · -- `cdist = 2`
    rcases (cdist_eq_two_iff_shift (by omega : 4 ≤ n) i j).1 h2 with hdir | hdir
    · have hj : j = i + 2 := eq_add_two_of_sub_eq_two hdir
      subst hj
      by_cases hi0 : i = 0
      · subst hi0
        simp only [zero_add] at h2 ⊢
        have hCP : (CP n).edist (Sum.inl (0 : Fin n)) (Sum.inl (2 : Fin n)) = 2 :=
          CP_edist_ll_two hn h2
        rw [hCP, deltaH_l0_l2 hn, weight_two]
        have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl (0 : Fin n)) (Sum.inl (2 : Fin n))) := by
          have := weight_antitone (H_edist_l0_l2_le_three hn)
          rwa [weight_three] at this
        linarith
      · by_cases him1 : i = -1
        · subst him1
          rw [neg_one_add_two (by omega)] at h2 ⊢
          have hCP : (CP n).edist (Sum.inl (-1 : Fin n)) (Sum.inl (1 : Fin n)) = 2 :=
            CP_edist_ll_two hn h2
          rw [hCP, deltaH_lneg1_l1 hn, weight_two]
          have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl (-1 : Fin n)) (Sum.inl (1 : Fin n))) := by
            rw [SimpleGraph.edist_comm]
            have := weight_antitone (H_edist_l1_lneg1_le_three hn)
            rwa [weight_three] at this
          linarith
        · have hH1 : (Hcyc n).Adj (Sum.inl i) (Sum.inl (i + 1)) :=
            H_adj_ll.2 ⟨cycle_adj_self_succ (by omega) i, ll_edge_self_succ_ne hn hi0⟩
          have hH2 : (Hcyc n).Adj (Sum.inl (i + 1)) (Sum.inl (i + 2)) :=
            H_adj_ll.2 ⟨cycle_adj_succ_succ (by omega) i, ll_edge_succ_succ_ne hn him1⟩
          have hHle : (Hcyc n).edist (Sum.inl i) (Sum.inl (i + 2)) ≤ 2 := edist_le_two hH1 hH2
          have hCP : (CP n).edist (Sum.inl i) (Sum.inl (i + 2)) = 2 := CP_edist_ll_two hn h2
          rw [hCP, weight_two]
          have hw : (1/4 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl i) (Sum.inl (i + 2))) := by
            have := weight_antitone hHle
            rwa [weight_two] at this
          have hd := deltaH_nonneg (Sum.inl i) (Sum.inl (i + 2))
          linarith
    · have hj : j = i - 2 := eq_sub_two_of_sub_eq_neg_two (by omega) hdir
      subst hj
      by_cases hi1 : i = 1
      · subst hi1
        rw [one_sub_two (by omega)] at h2 ⊢
        have hCP : (CP n).edist (Sum.inl (1 : Fin n)) (Sum.inl (-1 : Fin n)) = 2 :=
          CP_edist_ll_two hn h2
        rw [hCP, deltaH_l1_lneg1 hn, weight_two]
        have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl (1 : Fin n)) (Sum.inl (-1 : Fin n))) := by
          have := weight_antitone (H_edist_l1_lneg1_le_three hn)
          rwa [weight_three] at this
        linarith
      · by_cases hi2 : i = 2
        · subst hi2
          rw [sub_self] at h2 ⊢
          have hCP : (CP n).edist (Sum.inl (2 : Fin n)) (Sum.inl (0 : Fin n)) = 2 :=
            CP_edist_ll_two hn h2
          rw [hCP, deltaH_l2_l0 hn, weight_two]
          have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl (2 : Fin n)) (Sum.inl (0 : Fin n))) := by
            rw [SimpleGraph.edist_comm]
            have := weight_antitone (H_edist_l0_l2_le_three hn)
            rwa [weight_three] at this
          linarith
        · have hH1 : (Hcyc n).Adj (Sum.inl i) (Sum.inl (i - 1)) :=
            H_adj_ll.2 ⟨cycle_adj_self_pred (by omega) i, ll_edge_self_pred_ne hn hi1⟩
          have hH2 : (Hcyc n).Adj (Sum.inl (i - 1)) (Sum.inl (i - 2)) :=
            H_adj_ll.2 ⟨cycle_adj_pred_pred (by omega) i, ll_edge_pred_pred_ne hn hi2⟩
          have hHle : (Hcyc n).edist (Sum.inl i) (Sum.inl (i - 2)) ≤ 2 := edist_le_two hH1 hH2
          have hCP : (CP n).edist (Sum.inl i) (Sum.inl (i - 2)) = 2 := CP_edist_ll_two hn h2
          rw [hCP, weight_two]
          have hw : (1/4 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl i) (Sum.inl (i - 2))) := by
            have := weight_antitone hHle
            rwa [weight_two] at this
          have hd := deltaH_nonneg (Sum.inl i) (Sum.inl (i - 2))
          linarith
  · -- `3 ≤ cdist`
    have hCP : (CP n).edist (Sum.inl i) (Sum.inl j) = 3 := CP_edist_ll_three hn h3
    have hHle : (Hcyc n).edist (Sum.inl i) (Sum.inl j) ≤ 3 :=
      edist_le_three (H := Hcyc n) (H_adj_lr_self i)
        (H_adj_rr_far (by omega : 2 ≤ cdist i j)) (H_adj_rl_self j)
    rw [hCP, weight_three]
    have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl i) (Sum.inl j)) := by
      have := weight_antitone hHle
      rwa [weight_three] at this
    have hd := deltaH_nonneg (Sum.inl i) (Sum.inl j)
    linarith

lemma weight_le_H_lr (hn : 8 ≤ n) (i j : Fin n) :
    weight ((CP n).edist (Sum.inl i) (Sum.inr j)) - deltaH (Sum.inl i) (Sum.inr j) ≤
      weight ((Hcyc n).edist (Sum.inl i) (Sum.inr j)) := by
  by_cases hij : i = j
  · subst hij
    rw [CP_edist_lr hn, if_pos rfl]
    have hHe : (Hcyc n).edist (Sum.inl i) (Sum.inr i) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.2 (H_adj_lr.2 rfl)
    rw [hHe, weight_one]
    have hd := deltaH_nonneg (Sum.inl i) (Sum.inr i)
    linarith
  · rw [CP_edist_lr hn, if_neg hij]
    by_cases hc : cdist i j = 1
    · by_cases hsup : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
      · rcases hsup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [deltaH_l0_r1 hn, weight_two]
          have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl (0 : Fin n)) (Sum.inr (1 : Fin n))) := by
            have := weight_antitone (H_edist_l0_r1_le_three hn)
            rwa [weight_three] at this
          linarith
        · rw [deltaH_l1_r0 hn, weight_two]
          have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl (1 : Fin n)) (Sum.inr (0 : Fin n))) := by
            have := weight_antitone (H_edist_l1_r0_le_three hn)
            rwa [weight_three] at this
          linarith
      · have hH1 : (Hcyc n).Adj (Sum.inl i) (Sum.inl j) :=
          H_adj_ll.2 ⟨(cdist_eq_one_iff i j).1 hc, ll_edge_ne_of_not_support hsup⟩
        have hH2 : (Hcyc n).Adj (Sum.inl j) (Sum.inr j) := H_adj_lr.2 rfl
        have hHle : (Hcyc n).edist (Sum.inl i) (Sum.inr j) ≤ 2 := edist_le_two hH1 hH2
        rw [weight_two]
        have hw : (1/4 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl i) (Sum.inr j)) := by
          have := weight_antitone hHle
          rwa [weight_two] at this
        have hd := deltaH_nonneg (Sum.inl i) (Sum.inr j)
        linarith
    · have h2 : 2 ≤ cdist i j := by
        have := cdist_pos hij; omega
      have hH1 : (Hcyc n).Adj (Sum.inl i) (Sum.inr i) := H_adj_lr.2 rfl
      have hH2 : (Hcyc n).Adj (Sum.inr i) (Sum.inr j) := H_adj_rr_far h2
      have hHle : (Hcyc n).edist (Sum.inl i) (Sum.inr j) ≤ 2 := edist_le_two hH1 hH2
      rw [weight_two]
      have hw : (1/4 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inl i) (Sum.inr j)) := by
        have := weight_antitone hHle
        rwa [weight_two] at this
      have hd := deltaH_nonneg (Sum.inl i) (Sum.inr j)
      linarith

lemma weight_le_H_rl (hn : 8 ≤ n) (i j : Fin n) :
    weight ((CP n).edist (Sum.inr i) (Sum.inl j)) - deltaH (Sum.inr i) (Sum.inl j) ≤
      weight ((Hcyc n).edist (Sum.inr i) (Sum.inl j)) := by
  by_cases hij : i = j
  · subst hij
    rw [CP_edist_rl hn, if_pos rfl]
    have hHe : (Hcyc n).edist (Sum.inr i) (Sum.inl i) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.2 (H_adj_rl.2 rfl)
    rw [hHe, weight_one]
    have hd := deltaH_nonneg (Sum.inr i) (Sum.inl i)
    linarith
  · rw [CP_edist_rl hn, if_neg hij]
    by_cases hc : cdist i j = 1
    · by_cases hsup : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
      · rcases hsup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [deltaH_r0_l1 hn, weight_two]
          have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inr (0 : Fin n)) (Sum.inl (1 : Fin n))) := by
            rw [SimpleGraph.edist_comm]
            have := weight_antitone (H_edist_l1_r0_le_three hn)
            rwa [weight_three] at this
          linarith
        · rw [deltaH_r1_l0 hn, weight_two]
          have hw : (1/8 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inr (1 : Fin n)) (Sum.inl (0 : Fin n))) := by
            rw [SimpleGraph.edist_comm]
            have := weight_antitone (H_edist_l0_r1_le_three hn)
            rwa [weight_three] at this
          linarith
      · have hH1 : (Hcyc n).Adj (Sum.inr i) (Sum.inl i) := H_adj_rl.2 rfl
        have hH2 : (Hcyc n).Adj (Sum.inl i) (Sum.inl j) :=
          H_adj_ll.2 ⟨(cdist_eq_one_iff i j).1 hc, ll_edge_ne_of_not_support hsup⟩
        have hHle : (Hcyc n).edist (Sum.inr i) (Sum.inl j) ≤ 2 := edist_le_two hH1 hH2
        rw [weight_two]
        have hw : (1/4 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inr i) (Sum.inl j)) := by
          have := weight_antitone hHle
          rwa [weight_two] at this
        have hd := deltaH_nonneg (Sum.inr i) (Sum.inl j)
        linarith
    · have h2 : 2 ≤ cdist i j := by
        have := cdist_pos hij; omega
      have hH1 : (Hcyc n).Adj (Sum.inr i) (Sum.inr j) := H_adj_rr_far h2
      have hH2 : (Hcyc n).Adj (Sum.inr j) (Sum.inl j) := H_adj_rl.2 rfl
      have hHle : (Hcyc n).edist (Sum.inr i) (Sum.inl j) ≤ 2 := edist_le_two hH1 hH2
      rw [weight_two]
      have hw : (1/4 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inr i) (Sum.inl j)) := by
        have := weight_antitone hHle
        rwa [weight_two] at this
      have hd := deltaH_nonneg (Sum.inr i) (Sum.inl j)
      linarith

lemma weight_le_H_rr (hn : 8 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    weight ((CP n).edist (Sum.inr i) (Sum.inr j)) - deltaH (Sum.inr i) (Sum.inr j) ≤
      weight ((Hcyc n).edist (Sum.inr i) (Sum.inr j)) := by
  rw [deltaH_rr, sub_zero]
  by_cases hc : cdist i j = 1
  · rw [CP_edist_rr_two hn hc]
    rcases (cdist_eq_one_iff_shift (by omega : 3 ≤ n) i j).1 hc with hdir | hdir
    · have hj : j = i + 1 := by
        have := (sub_eq_iff_eq_add).1 hdir
        rwa [add_comm] at this
      subst hj
      have hH1 : (Hcyc n).Adj (Sum.inr i) (Sum.inr (i + 3)) :=
        H_adj_rr_far (by rw [cdist_add_three_self (by omega)]; norm_num)
      have hH2 : (Hcyc n).Adj (Sum.inr (i + 3)) (Sum.inr (i + 1)) :=
        H_adj_rr_far (by rw [cdist_comm, cdist_add_one_add_three (by omega)])
      have hHle : (Hcyc n).edist (Sum.inr i) (Sum.inr (i + 1)) ≤ 2 := edist_le_two hH1 hH2
      rw [weight_two]
      have hw : (1/4 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inr i) (Sum.inr (i + 1))) := by
        have := weight_antitone hHle
        rwa [weight_two] at this
      linarith
    · have hj : j = i - 1 := by
        have := (sub_eq_iff_eq_add).1 hdir
        rw [show (-1 : Fin n) + i = i - 1 from by abel_nf] at this
        exact this
      subst hj
      have hH1 : (Hcyc n).Adj (Sum.inr i) (Sum.inr (i + 3)) :=
        H_adj_rr_far (by rw [cdist_add_three_self (by omega)]; norm_num)
      have hH2 : (Hcyc n).Adj (Sum.inr (i + 3)) (Sum.inr (i - 1)) :=
        H_adj_rr_far (by rw [cdist_comm, cdist_sub_one_add_three (by omega)]; norm_num)
      have hHle : (Hcyc n).edist (Sum.inr i) (Sum.inr (i - 1)) ≤ 2 := edist_le_two hH1 hH2
      rw [weight_two]
      have hw : (1/4 : ℚ) ≤ weight ((Hcyc n).edist (Sum.inr i) (Sum.inr (i - 1))) := by
        have := weight_antitone hHle
        rwa [weight_two] at this
      linarith
  · have h2 : 2 ≤ cdist i j := by
      have := cdist_pos hij; omega
    rw [CP_edist_rr_one hn h2]
    have hAdj : (Hcyc n).Adj (Sum.inr i) (Sum.inr j) := H_adj_rr_far h2
    have hHe : (Hcyc n).edist (Sum.inr i) (Sum.inr j) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.2 hAdj
    rw [hHe, weight_one]

/-! ## Pointwise inequality -/

lemma weight_deltaH (hn : 8 ≤ n) {x y : Fin n ⊕ Fin n} (hxy : x ≠ y) :
    weight ((CP n).edist x y) - deltaH x y ≤ weight ((Hcyc n).edist x y) := by
  rcases x with i | i <;> rcases y with j | j
  · exact weight_le_H_ll hn (by simpa using hxy)
  · exact weight_le_H_lr hn i j
  · exact weight_le_H_rl hn i j
  · exact weight_le_H_rr hn (by simpa using hxy)

/-! ## Summing over all ordered pairs -/

theorem drop_cycle {n : ℕ} [NeZero n] (hn : 8 ≤ n) :
    closeness ((CP n).deleteEdges {s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n))}) ≥
      closeness (CP n) - (15 / 8 : ℚ) := by
  have hmain : (∑ x : Fin n ⊕ Fin n,
      ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
        (weight ((CP n).edist x y) - deltaH x y)) ≤ closeness (Hcyc n) := by
    simp only [closeness]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y hy
    exact weight_deltaH hn (Finset.mem_erase.1 hy).1.symm
  have hEq : (∑ x : Fin n ⊕ Fin n,
      ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
        (weight ((CP n).edist x y) - deltaH x y)) =
      closeness (CP n) - 15 / 8 := by
    have hsplit : (∑ x : Fin n ⊕ Fin n,
        ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x,
          (weight ((CP n).edist x y) - deltaH x y)) =
        (∑ x : Fin n ⊕ Fin n,
          ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, weight ((CP n).edist x y)) -
        (∑ x : Fin n ⊕ Fin n,
          ∑ y ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase x, deltaH x y) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_sub_distrib]
    rw [hsplit, sum_deltaH hn]
    simp only [closeness]
  rw [hEq] at hmain
  exact hmain

/-- The same statement with the small numerals written as explicit `Fin` values,
so that it does not require a `NeZero n` instance in the statement. -/
theorem drop_cycle_noNeZero {n : ℕ} (hn : 8 ≤ n) :
    closeness ((CP n).deleteEdges
        {s(Sum.inl (⟨0, by omega⟩ : Fin n), Sum.inl (⟨1, by omega⟩ : Fin n))}) ≥
      closeness (CP n) - (15 / 8 : ℚ) := by
  haveI : NeZero n := ⟨by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin n) = (0 : Fin n) := by
    apply Fin.ext; rfl
  have h1 : (⟨1, by omega⟩ : Fin n) = (1 : Fin n) := by
    apply Fin.ext
    rw [val_one_eq (by omega)]
  rw [h0, h1]
  exact drop_cycle hn

end Dangalchev2026


namespace Dangalchev2026
open SimpleGraph

/-- Final assembly, assuming the two non-matching drop bounds. -/
lemma residual_eq_of_drops {n : ℕ} [NeZero n] (hn : 8 ≤ n)
    (drop_cycle : closeness ((CP n).deleteEdges {s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n))}) ≥
      closeness (CP n) - (15 / 8 : ℚ))
    (drop_compl : ∀ d : Fin n, 2 ≤ cdist (0 : Fin n) d →
      closeness ((CP n).deleteEdges {s(Sum.inr (0 : Fin n), Sum.inr d)}) ≥
        closeness (CP n) - 2) :
    residual (CP n) = (((9 * (n : ℚ) ^ 2 + 2) / 8 : ℚ) : WithTop ℚ) := by
  have hC : closeness (CP n) = (9 * (n : ℚ) ^ 2 + 3 * n) / 8 := thm12 n (by omega)
  have hnq : (8 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [Dangalchev2026.residual]
  refine le_antisymm ?_ ?_
  · -- upper bound: a matching edge
    have hmem : s(Sum.inl (0 : Fin n), Sum.inr (0 : Fin n)) ∈ (CP n).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact CP_adj_lr.2 rfl
    have hle := Finset.inf_le (s := (CP n).edgeFinset)
      (f := fun e => ((closeness ((CP n).deleteEdges {e}) : ℚ) : WithTop ℚ)) hmem
    refine hle.trans ?_
    rw [closeness_delete_matching hn (0 : Fin n), hC]
    rw [WithTop.coe_le_coe]
    nlinarith [hnq]
  · -- lower bound: every edge
    apply Finset.le_inf
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rcases u with i | i <;> rcases v with j | j
      · -- L,L: a cycle edge
        have hcyc : (cycleGraph n).Adj i j := he
        rw [cycleGraph_adj'] at hcyc
        have hn2 : 1 < n := by omega
        have hji : j = i + 1 ∨ j = i - 1 := by
          rcases hcyc with h | h
          · right
            have hsub : i - j = 1 := Fin.ext (by simpa [Nat.mod_eq_of_lt hn2] using h)
            apply eq_sub_iff_add_eq.2
            rw [add_comm]
            exact ((sub_eq_iff_eq_add).1 hsub).symm
          · left
            have hsub : j - i = 1 := Fin.ext (by simpa [Nat.mod_eq_of_lt hn2] using h)
            rw [add_comm]
            exact (sub_eq_iff_eq_add).1 hsub
        rcases hji with hji | hji
        · -- j = i+1: rotate by -i to L0L1
          have hiso : (CP n).deleteEdges {s(Sum.inl i, Sum.inl j)} ≃g
              (CP n).deleteEdges {s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n))} := by
            have h := rotIsoDelEdge (-i) (s(Sum.inl i, Sum.inl j))
            have hmap : Sym2.map (rotEquiv (-i)) s(Sum.inl i, Sum.inl j) =
                s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n)) := by
              rw [hji]
              simp [rotEquiv, add_comm, add_left_comm, add_assoc]
            rwa [hmap] at h
          rw [closeness_of_iso hiso, WithTop.coe_le_coe]
          calc (9 * (n : ℚ) ^ 2 + 2) / 8 ≤ closeness (CP n) - (15 / 8 : ℚ) := by
                rw [hC]; nlinarith
            _ ≤ closeness ((CP n).deleteEdges {s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n))}) :=
                drop_cycle
        · -- j = i-1: rotate by -j to L0L1 (i = j+1)
          have hiso : (CP n).deleteEdges {s(Sum.inl i, Sum.inl j)} ≃g
              (CP n).deleteEdges {s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n))} := by
            have h := rotIsoDelEdge (-j) (s(Sum.inl i, Sum.inl j))
            have hi : i = j + 1 := by rw [hji]; abel
            have hmap : Sym2.map (rotEquiv (-j)) s(Sum.inl i, Sum.inl j) =
                s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n)) := by
              rw [hi]
              simp [rotEquiv, add_comm, add_left_comm, add_assoc]
            rwa [hmap] at h
          rw [closeness_of_iso hiso, WithTop.coe_le_coe]
          calc (9 * (n : ℚ) ^ 2 + 2) / 8 ≤ closeness (CP n) - (15 / 8 : ℚ) := by
                rw [hC]; nlinarith
            _ ≤ closeness ((CP n).deleteEdges {s(Sum.inl (0 : Fin n), Sum.inl (1 : Fin n))}) :=
                drop_cycle
      · -- L,R: matching edge
        rw [CP_adj_lr] at he
        subst j
        rw [closeness_delete_matching hn i, hC, WithTop.coe_le_coe]
        nlinarith [hnq]
      · -- R,L: matching edge
        rw [CP_adj_rl] at he
        subst j
        rw [show s(Sum.inr i, Sum.inl i) = s(Sum.inl i, Sum.inr i) from Sym2.eq_swap]
        rw [closeness_delete_matching hn i, hC, WithTop.coe_le_coe]
        nlinarith [hnq]
      · -- R,R: complement edge
        have hd : 2 ≤ cdist i j := compl_adj_cdist.1 he
        have hd0 : 2 ≤ cdist (0 : Fin n) (j - i) := by
          have h := cdist_add_add i 0 (j - i)
          rw [zero_add, sub_add_cancel] at h
          rw [← h]
          exact hd
        have hiso : (CP n).deleteEdges {s(Sum.inr i, Sum.inr j)} ≃g
            (CP n).deleteEdges {s(Sum.inr (0 : Fin n), Sum.inr (j - i))} := by
          have h := rotIsoDelEdge (-i) (s(Sum.inr i, Sum.inr j))
          have hmap : Sym2.map (rotEquiv (-i)) s(Sum.inr i, Sum.inr j) =
              s(Sum.inr (0 : Fin n), Sum.inr (j - i)) := by
            simp [rotEquiv, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          rwa [hmap] at h
        rw [closeness_of_iso hiso, WithTop.coe_le_coe]
        calc (9 * (n : ℚ) ^ 2 + 2) / 8 ≤ closeness (CP n) - 2 := by
              rw [hC]; nlinarith [hnq]
          _ ≤ closeness ((CP n).deleteEdges {s(Sum.inr (0 : Fin n), Sum.inr (j - i))}) :=
              drop_compl (j - i) hd0

end Dangalchev2026


open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) (hn : 8 ≤ n) :
    residual (compPrism (cycleGraph n)) =
      (((9 * (n : ℚ) ^ 2 + 2) / 8 : ℚ) : WithTop ℚ) := by
  haveI : NeZero n := ⟨by omega⟩
  exact Dangalchev2026.residual_eq_of_drops (n := n) hn
    (Dangalchev2026.drop_cycle (n := n) hn)
    (Dangalchev2026.drop_compl (n := n) hn)
