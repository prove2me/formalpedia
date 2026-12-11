-- Prove2me | solution 1 for Dangalchev2026.thm14
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T13:49:39.63777+00:00
-- url     : https://prove2.me/submissions/1506a865-83b2-4e59-b8f0-d027e00aa509

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_7a.hex_a2.Thm_Dangalchev2026_thm12
import Mathlib
set_option autoImplicit false

/-!
# Additional closeness of the complementary prism of a cycle

We prove `Dangalchev2026.thm14`: for `n ≥ 8`,
`additional (compPrism (cycleGraph n)) = (9 n^2 + 3 n + 14) / 8`.

The file contains the distance table of the complementary prism and the analysis
of the closeness gain obtained by adding one non-edge.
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

/-! ### Small concrete cyclic distances -/

lemma val_five_eq (hn : 6 ≤ n) : ((5 : Fin n)).val = 5 := by
  have h := Nat.mod_eq_of_lt (by omega : 5 < n)
  simpa using h

lemma four_add_one_eq (hn : 6 ≤ n) : (4 : Fin n) + 1 = 5 := by
  apply Fin.ext
  rw [Fin.val_add_eq_ite, val_four_eq (by omega), val_one_eq (by omega), val_five_eq hn]
  rw [if_neg (by omega : ¬ n ≤ 4 + 1)]

lemma cdist_zero_four (hn : 8 ≤ n) : cdist (0 : Fin n) (4 : Fin n) = 4 := by
  rw [cdist_zero, val_four_eq (by omega)]
  rw [min_eq_left (by omega : 4 ≤ n - 4)]

lemma cdist_zero_five_ge_three (hn : 8 ≤ n) : 3 ≤ cdist (0 : Fin n) (5 : Fin n) := by
  rw [cdist_zero, val_five_eq (by omega)]
  exact le_min (by norm_num) (by omega)

lemma cdist_one_four (hn : 8 ≤ n) : cdist (1 : Fin n) (4 : Fin n) = 3 := by
  have h := cdist_add_add (a := (1 : Fin n)) (i := (0 : Fin n)) (j := (3 : Fin n))
  have e : (0 : Fin n) + 1 = 1 := by abel_nf
  have e2 : (3 : Fin n) + 1 = 4 := three_add_one_eq (by omega)
  rw [e, e2] at h
  rw [h, cdist_zero_three (by omega)]

lemma cdist_neg_one_four (hn : 8 ≤ n) :
    cdist (-1 : Fin n) (4 : Fin n) = cdist (0 : Fin n) (5 : Fin n) := by
  have h := cdist_add_add (a := (1 : Fin n)) (i := (-1 : Fin n)) (j := (4 : Fin n))
  have e1 : (-1 : Fin n) + 1 = 0 := by abel_nf
  have e2 : (4 : Fin n) + 1 = 5 := four_add_one_eq (by omega)
  rw [e1, e2] at h
  exact h.symm

lemma cdist_neg_one_four_ge_three (hn : 8 ≤ n) : 3 ≤ cdist (-1 : Fin n) (4 : Fin n) := by
  rw [cdist_neg_one_four hn]
  exact cdist_zero_five_ge_three hn

/-! ### Cyclic distance to zero and shifted indices -/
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

lemma cdist_self_succ (hn : 3 ≤ n) (i : Fin n) : cdist i (i + 1) = 1 := by
  rw [cdist_eq_one_iff_shift hn i (i + 1)]
  left; abel_nf

lemma cdist_self_pred (hn : 3 ≤ n) (i : Fin n) : cdist i (i - 1) = 1 := by
  rw [cdist_eq_one_iff_shift hn i (i - 1)]
  right; abel_nf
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

/-- Left-left distance `3` from cyclic distance at least `3`. -/
lemma CP_edist_ll_three (hn : 8 ≤ n) {i j : Fin n} (h : 3 ≤ cdist i j) :
    (CP n).edist (Sum.inl i) (Sum.inl j) = 3 := by
  rw [CP_edist_ll hn]
  rw [if_neg (by intro hij; subst hij; simp [cdist_self] at h),
    if_neg (by omega : cdist i j ≠ 1), if_neg (by omega : cdist i j ≠ 2)]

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

/-! ## Adding one edge to the complementary prism -/

/-- `CP n` together with the extra edge `x — y`. -/
abbrev AddE (x y : Fin n ⊕ Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  CP n ⊔ fromEdgeSet {s(x, y)}

lemma AddE_comm (x y : Fin n ⊕ Fin n) : AddE x y = AddE y x := by
  unfold AddE
  rw [Sym2.eq_swap]

lemma CP_le_AddE (x y : Fin n ⊕ Fin n) : CP n ≤ AddE x y := le_sup_left

lemma edist_AddE_le (x y u v : Fin n ⊕ Fin n) :
    (AddE x y).edist u v ≤ (CP n).edist u v :=
  edist_le_of_le (CP_le_AddE x y) u v

lemma AddE_adj_iff {x y : Fin n ⊕ Fin n} (hxy : x ≠ y) (u v : Fin n ⊕ Fin n) :
    (AddE x y).Adj u v ↔
      (CP n).Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  unfold AddE
  rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨h1, h2⟩, by rw [h1, h2]; exact hxy⟩
    · exact Or.inr ⟨Or.inr ⟨h1, h2⟩, by rw [h1, h2]; exact hxy.symm⟩

/-- The complementary prism of a cycle has diameter at most `3`. -/
lemma CP_edist_le_three (hn : 8 ≤ n) (u v : Fin n ⊕ Fin n) :
    (CP n).edist u v ≤ 3 := by
  rcases u with i | i <;> rcases v with j | j
  · rw [CP_edist_ll hn]; split_ifs <;> norm_num
  · rw [CP_edist_lr hn]; split_ifs <;> norm_num
  · rw [CP_edist_rl hn]; split_ifs <;> norm_num
  · rw [CP_edist_rr hn]; split_ifs <;> norm_num

/-- A pair involving a right vertex is at distance at most `2`. -/
lemma CP_edist_inr_le_two (hn : 8 ≤ n) (i : Fin n) (v : Fin n ⊕ Fin n) :
    (CP n).edist (Sum.inr i) v ≤ 2 := by
  rcases v with j | j
  · rw [CP_edist_rl hn]; split_ifs <;> norm_num
  · rw [CP_edist_rr hn]; split_ifs <;> norm_num

lemma CP_edist_left_right_le_two (hn : 8 ≤ n) (i j : Fin n) :
    (CP n).edist (Sum.inl i) (Sum.inr j) ≤ 2 := by
  rw [CP_edist_lr hn]; split_ifs <;> norm_num

lemma CP_edist_right_left_le_two (hn : 8 ≤ n) (i j : Fin n) :
    (CP n).edist (Sum.inr i) (Sum.inl j) ≤ 2 := by
  rw [CP_edist_rl hn]; split_ifs <;> norm_num

/-- Neighbours of a left vertex of the complementary prism. -/
lemma CP_neighbors_inl (hn : 3 ≤ n) (i : Fin n) (w : Fin n ⊕ Fin n) :
    (CP n).Adj (Sum.inl i) w ↔
      w = Sum.inl (i + 1) ∨ w = Sum.inl (i - 1) ∨ w = Sum.inr i := by
  cases w with
  | inl j =>
    rw [CP_adj_ll, ← cdist_eq_one_iff, cdist_eq_one_iff_shift hn]
    constructor
    · rintro (h | h)
      · left
        have h' : j = 1 + i := (sub_eq_iff_eq_add).1 h
        rw [h', add_comm]
      · right; left
        have h' : j = -1 + i := (sub_eq_iff_eq_add).1 h
        rw [h']
        congr 1
        abel_nf
    · rintro (h | h | h)
      · left
        have h' : j = i + 1 := Sum.inl.inj h
        rw [h']
        abel_nf
      · right
        have h' : j = i - 1 := Sum.inl.inj h
        rw [h']
        abel_nf
      · exact absurd h (by simp)
  | inr j =>
    rw [CP_adj_lr]
    constructor
    · intro h
      right; right
      exact congrArg Sum.inr h.symm
    · rintro (h | h | h)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact (Sum.inr.inj h).symm

/-- Neighbours of a right vertex of the complementary prism. -/
lemma CP_neighbors_inr (i : Fin n) (w : Fin n ⊕ Fin n) :
    (CP n).Adj (Sum.inr i) w ↔
      w = Sum.inl i ∨ ∃ j : Fin n, w = Sum.inr j ∧ 2 ≤ cdist i j := by
  cases w with
  | inl j =>
    rw [CP_adj_rl]
    constructor
    · intro h
      left
      exact congrArg Sum.inl h.symm
    · rintro (h | ⟨k, hk, -⟩)
      · exact (Sum.inl.inj h).symm
      · exact absurd hk (by simp)
  | inr j =>
    rw [CP_adj_rr, compl_adj_cdist]
    constructor
    · intro h
      exact Or.inr ⟨j, rfl, h⟩
    · rintro (h | ⟨k, hk, h⟩)
      · exact absurd h (by simp)
      · rw [← Sum.inr.inj hk] at h
        exact h

/-! ## Pointwise comparison of weights -/

lemma weight_diff_nonneg (x y u v : Fin n ⊕ Fin n) :
    0 ≤ weight ((AddE x y).edist u v) - weight ((CP n).edist u v) := by
  have h := weight_le_weight (edist_AddE_le x y u v)
  linarith

/-- Pointwise upper bound for the weight gain when the edge `x — y` is added. -/
lemma weight_diff_le (hn : 8 ≤ n) {x y u v : Fin n ⊕ Fin n} (hxy : x ≠ y) :
    weight ((AddE x y).edist u v) - weight ((CP n).edist u v) ≤
      (if u = x ∧ v = y then (3 / 8 : ℚ) else 0) +
      (if u = y ∧ v = x then (3 / 8 : ℚ) else 0) +
      (if (CP n).edist u v = 3 ∧ (AddE x y).edist u v = 2 then (1 / 8 : ℚ) else 0) := by
  have hHG : (AddE x y).edist u v ≤ (CP n).edist u v := edist_AddE_le x y u v
  have hG3 : (CP n).edist u v ≤ 3 := CP_edist_le_three hn u v
  by_cases huv : u = v
  · subst huv
    have h1 : ¬ (u = x ∧ u = y) := by
      rintro ⟨h1, h2⟩
      exact hxy (h1.symm.trans h2)
    have h2 : ¬ (u = y ∧ u = x) := by
      rintro ⟨h1, h2⟩
      exact hxy (h2.symm.trans h1)
    simp [edist_self, h1, h2]
  by_cases hadd1 : u = x ∧ v = y
  · obtain ⟨hux, hvy⟩ := hadd1
    subst hux
    subst hvy
    have hH1 : (AddE u v).edist u v = 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj]
      exact (AddE_adj_iff hxy u v).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hw : (1 / 8 : ℚ) ≤ weight ((CP n).edist u v) := by
      have := weight_le_weight hG3
      simpa [weight_three] using this
    have e2 : (if u = v ∧ v = u then (3 / 8 : ℚ) else 0) = 0 := by simp [hxy]
    have e3 : (if (CP n).edist u v = 3 ∧ (AddE u v).edist u v = 2 then (1 / 8 : ℚ) else 0) =
        0 := by
      rw [hH1]; norm_num
    rw [if_pos ⟨rfl, rfl⟩, e2, e3, hH1, weight_one]
    linarith
  by_cases hadd2 : u = y ∧ v = x
  · obtain ⟨huy, hvx⟩ := hadd2
    subst huy
    subst hvx
    have hH1 : (AddE v u).edist u v = 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj]
      exact (AddE_adj_iff (x := v) (y := u) hxy u v).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hw : (1 / 8 : ℚ) ≤ weight ((CP n).edist u v) := by
      have := weight_le_weight hG3
      simpa [weight_three] using this
    have e3 : (if (CP n).edist u v = 3 ∧ (AddE v u).edist u v = 2 then (1 / 8 : ℚ) else 0) =
        0 := by
      rw [hH1]; norm_num
    rw [if_neg (by rintro ⟨h, -⟩; exact hxy h.symm), if_pos ⟨rfl, rfl⟩, e3, hH1, weight_one]
    linarith
  rw [if_neg hadd1, if_neg hadd2]
  by_cases hchg : (CP n).edist u v = 3 ∧ (AddE x y).edist u v = 2
  · rw [if_pos hchg, hchg.1, hchg.2, weight_three, weight_two]
    norm_num
  rw [if_neg hchg]
  have hAdj : (AddE x y).Adj u v ↔ (CP n).Adj u v := by
    rw [AddE_adj_iff hxy]
    constructor
    · rintro (h | h | h)
      · exact h
      · exact absurd h hadd1
      · exact absurd h hadd2
    · exact Or.inl
  lift (CP n).edist u v to ℕ using ne_top_of_le_ne_top (by simp) hG3 with k hk
  have hk3 : k ≤ 3 := by exact_mod_cast hG3
  have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl
  · exact absurd (SimpleGraph.edist_eq_zero_iff.1 hk.symm) huv
  · have hG1 : (CP n).edist u v = 1 := by simpa using hk.symm
    have hH1 : (AddE x y).edist u v = 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj]
      exact hAdj.2 (SimpleGraph.edist_eq_one_iff_adj.1 hG1)
    simp only [hG1, hH1]
    norm_num
  · have hG2 : (CP n).edist u v = 2 := by simpa using hk.symm
    have hnonG : ¬ (CP n).Adj u v := (SimpleGraph.edist_eq_two_iff.1 hG2).2.1
    have hnotadjH : ¬ (AddE x y).Adj u v := fun h => hnonG (hAdj.1 h)
    have h2le : (2 : ℕ∞) ≤ (AddE x y).edist u v := two_le_edist huv hnotadjH
    have hle2 : (AddE x y).edist u v ≤ 2 := hHG
    have hH2 : (AddE x y).edist u v = 2 := le_antisymm hle2 h2le
    simp only [hG2, hH2]
    norm_num
  · have hG3' : (CP n).edist u v = 3 := by simpa using hk.symm
    have hnonG : ¬ (CP n).Adj u v := by
      intro h
      rw [SimpleGraph.edist_eq_one_iff_adj.2 h] at hG3'
      norm_num at hG3'
    have hnotadjH : ¬ (AddE x y).Adj u v := fun h => hnonG (hAdj.1 h)
    have h2le : (2 : ℕ∞) ≤ (AddE x y).edist u v := two_le_edist huv hnotadjH
    have hle3 : (AddE x y).edist u v ≤ 3 := hHG
    have hne2 : (AddE x y).edist u v ≠ 2 := by
      intro h
      exact hchg ⟨by norm_num, h⟩
    have h3le : (3 : ℕ∞) ≤ (AddE x y).edist u v := by
      have h2lt : (2 : ℕ∞) < (AddE x y).edist u v := lt_of_le_of_ne h2le (Ne.symm hne2)
      calc (3 : ℕ∞) = 2 + 1 := by norm_num
        _ ≤ (AddE x y).edist u v := Order.add_one_le_of_lt h2lt
    have hH3 : (AddE x y).edist u v = 3 := le_antisymm hle3 h3le
    simp only [hG3', hH3]
    norm_num

/-- Pointwise lower bound for the weight gain when the added edge already has distance `3`. -/
lemma weight_diff_ge_of_edist_three {x y u v : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (hd : (CP n).edist x y = 3) :
    (if u = x ∧ v = y then (3 / 8 : ℚ) else 0) +
      (if u = y ∧ v = x then (3 / 8 : ℚ) else 0) +
      (if (CP n).edist u v = 3 ∧ (AddE x y).edist u v = 2 then (1 / 8 : ℚ) else 0) ≤
      weight ((AddE x y).edist u v) - weight ((CP n).edist u v) := by
  by_cases hadd1 : u = x ∧ v = y
  · obtain ⟨hux, hvy⟩ := hadd1
    subst hux
    subst hvy
    have hH1 : (AddE u v).edist u v = 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj]
      exact (AddE_adj_iff hxy u v).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hval : weight ((AddE u v).edist u v) - weight ((CP n).edist u v) = 3 / 8 := by
      rw [hH1, hd, weight_one, weight_three]
      norm_num
    have e2 : (if u = v ∧ v = u then (3 / 8 : ℚ) else 0) = 0 := by simp [hxy]
    have e3 : (if (CP n).edist u v = 3 ∧ (AddE u v).edist u v = 2 then (1 / 8 : ℚ) else 0) =
        0 := by
      rw [hH1]; norm_num
    rw [if_pos ⟨rfl, rfl⟩, e2, e3]
    linarith
  by_cases hadd2 : u = y ∧ v = x
  · obtain ⟨huy, hvx⟩ := hadd2
    subst huy
    subst hvx
    have hd' : (CP n).edist u v = 3 := by
      rw [SimpleGraph.edist_comm]
      exact hd
    have hH1 : (AddE v u).edist u v = 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj]
      exact (AddE_adj_iff (x := v) (y := u) hxy u v).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hval : weight ((AddE v u).edist u v) - weight ((CP n).edist u v) = 3 / 8 := by
      rw [hH1, hd', weight_one, weight_three]
      norm_num
    have e3 : (if (CP n).edist u v = 3 ∧ (AddE v u).edist u v = 2 then (1 / 8 : ℚ) else 0) =
        0 := by
      rw [hH1]; norm_num
    rw [if_neg (by rintro ⟨h, -⟩; exact hxy h.symm), if_pos ⟨rfl, rfl⟩, e3]
    linarith
  rw [if_neg hadd1, if_neg hadd2]
  by_cases hchg : (CP n).edist u v = 3 ∧ (AddE x y).edist u v = 2
  · rw [if_pos hchg, hchg.1, hchg.2, weight_three, weight_two]
    norm_num
  · rw [if_neg hchg]
    have := weight_diff_nonneg x y u v
    linarith

/-- A two-step path witnessing distance `2` between two vertices at old distance `3`
uses the added edge. -/
lemma two_path_cases {x y : Fin n ⊕ Fin n} (hxy : x ≠ y) {u v : Fin n ⊕ Fin n}
    (hG : (CP n).edist u v = 3) (hH : (AddE x y).edist u v = 2) :
    ∃ w, (AddE x y).Adj u w ∧ (AddE x y).Adj w v ∧
      ¬ ((CP n).Adj u w ∧ (CP n).Adj w v) := by
  obtain ⟨w, hw⟩ := (SimpleGraph.edist_eq_two_iff.1 hH).2.2
  rw [SimpleGraph.mem_commonNeighbors] at hw
  refine ⟨w, hw.1, hw.2.symm, ?_⟩
  rintro ⟨h1, h2⟩
  have hle : (CP n).edist u v ≤ 2 := edist_le_two h1 h2
  rw [hG] at hle
  norm_num at hle

/-! ## Bounding the pairs that change -/

lemma T_ll_subset (hn : 8 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inl i) (Sum.inl j)).edist p.1 p.2 = 2)) ⊆
    (({(Sum.inl (i + 1) : Fin n ⊕ Fin n), Sum.inl (i - 1)} ×ˢ ({Sum.inl j} : Finset (Fin n ⊕ Fin n))) ∪
     (({Sum.inl i} : Finset (Fin n ⊕ Fin n)) ×ˢ ({(Sum.inl (j + 1) : Fin n ⊕ Fin n), Sum.inl (j - 1)} : Finset (Fin n ⊕ Fin n))) ∪
     (({(Sum.inl (j + 1) : Fin n ⊕ Fin n), Sum.inl (j - 1)} : Finset (Fin n ⊕ Fin n)) ×ˢ ({Sum.inl i} : Finset (Fin n ⊕ Fin n))) ∪
     (({Sum.inl j} : Finset (Fin n ⊕ Fin n)) ×ˢ ({(Sum.inl (i + 1) : Fin n ⊕ Fin n), Sum.inl (i - 1)} : Finset (Fin n ⊕ Fin n)))) := by
  rintro ⟨u, v⟩ hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hG3, hH2⟩ := hp
  have hxy : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j := by
    intro h; exact hij (Sum.inl.inj h)
  obtain ⟨w, huw, hwv, hnotboth⟩ := two_path_cases hxy hG3 hH2
  have hn3 : 3 ≤ n := by omega
  rcases (AddE_adj_iff hxy u w).1 huw with hG1 | ⟨hu, hw⟩ | ⟨hu, hw⟩
  · rcases (AddE_adj_iff hxy w v).1 hwv with hG2 | ⟨hw', hv⟩ | ⟨hw', hv⟩
    · exact absurd ⟨hG1, hG2⟩ hnotboth
    · subst hw'
      subst hv
      rcases (CP_neighbors_inl hn3 i u).1 ((CP n).adj_symm hG1) with hu | hu | hu
      · subst hu; simp
      · subst hu; simp
      · subst hu
        exfalso
        have hle := CP_edist_right_left_le_two (n := n) hn i j
        rw [hG3] at hle
        norm_num at hle
    · subst hw'
      subst hv
      rcases (CP_neighbors_inl hn3 j u).1 ((CP n).adj_symm hG1) with hu | hu | hu
      · subst hu; simp
      · subst hu; simp
      · subst hu
        exfalso
        have hle := CP_edist_right_left_le_two (n := n) hn j i
        rw [hG3] at hle
        norm_num at hle
  · subst hu
    subst hw
    rcases (AddE_adj_iff hxy (Sum.inl j) v).1 hwv with hG2 | ⟨hw', hv⟩ | ⟨hw', hv⟩
    · rcases (CP_neighbors_inl hn3 j v).1 hG2 with hv | hv | hv
      · subst hv; simp
      · subst hv; simp
      · subst hv
        exfalso
        have hle := CP_edist_left_right_le_two (n := n) hn i j
        rw [hG3] at hle
        norm_num at hle
    · exact absurd (Sum.inl.inj hw') (Ne.symm hij)
    · subst hv
      exfalso
      rw [SimpleGraph.edist_self] at hG3
      norm_num at hG3
  · subst hu
    subst hw
    rcases (AddE_adj_iff hxy (Sum.inl i) v).1 hwv with hG2 | ⟨hw', hv⟩ | ⟨hw', hv⟩
    · rcases (CP_neighbors_inl hn3 i v).1 hG2 with hv | hv | hv
      · subst hv; simp
      · subst hv; simp
      · subst hv
        exfalso
        have hle := CP_edist_left_right_le_two (n := n) hn j i
        rw [hG3] at hle
        norm_num at hle
    · subst hv
      exfalso
      rw [SimpleGraph.edist_self] at hG3
      norm_num at hG3
    · exact absurd (Sum.inl.inj hw') hij

lemma T_lr_subset (hn : 8 ≤ n) {i j : Fin n} :
    (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inl i) (Sum.inr j)).edist p.1 p.2 = 2)) ⊆
    ({(Sum.inl i, Sum.inl j), (Sum.inl j, Sum.inl i)} : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n))) := by
  rintro ⟨u, v⟩ hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
  obtain ⟨hG3, hH2⟩ := hp
  have hxy : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp
  obtain ⟨w, huw, hwv, hnotboth⟩ := two_path_cases hxy hG3 hH2
  have hn3 : 3 ≤ n := by omega
  have hright : ∀ x : Fin n ⊕ Fin n, (CP n).edist x (Sum.inr j) ≤ 2 := by
    intro x
    rw [SimpleGraph.edist_comm]
    exact CP_edist_inr_le_two hn j x
  rcases (AddE_adj_iff hxy u w).1 huw with hG1 | ⟨hu, hw⟩ | ⟨hu, hw⟩
  · rcases (AddE_adj_iff hxy w v).1 hwv with hG2 | ⟨hw', hv⟩ | ⟨hw', hv⟩
    · exact absurd ⟨hG1, hG2⟩ hnotboth
    · subst hw'
      subst hv
      exfalso
      have hle := hright u
      rw [hG3] at hle
      norm_num at hle
    · subst hw'
      subst hv
      rcases (CP_neighbors_inr j u).1 ((CP n).adj_symm hG1) with hu' | ⟨k, hk, hck⟩
      · subst hu'
        exact Or.inr ⟨rfl, rfl⟩
      · subst hk
        exfalso
        have hle := CP_edist_right_left_le_two (n := n) hn k i
        rw [hG3] at hle
        norm_num at hle
  · subst hu
    subst hw
    rcases (AddE_adj_iff hxy (Sum.inr j) v).1 hwv with hG2 | ⟨hw', hv⟩ | ⟨hw', hv⟩
    · rcases (CP_neighbors_inr j v).1 hG2 with hv' | ⟨k, hk, hck⟩
      · subst hv'
        exact Or.inl ⟨rfl, rfl⟩
      · subst hk
        exfalso
        have hle := CP_edist_left_right_le_two (n := n) hn i k
        rw [hG3] at hle
        norm_num at hle
    · exact absurd hw' (by simp)
    · subst hv
      exfalso
      rw [SimpleGraph.edist_self] at hG3
      norm_num at hG3
  · subst hu
    subst hw
    exfalso
    have hle := CP_edist_inr_le_two (n := n) hn j v
    rw [hG3] at hle
    norm_num at hle

lemma T_lr_card_le_eight (hn : 8 ≤ n) {i j : Fin n} :
    (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inl i) (Sum.inr j)).edist p.1 p.2 = 2)).card ≤ 8 := by
  have hsub := T_lr_subset (n := n) hn (i := i) (j := j)
  have hcard : ({(Sum.inl i, Sum.inl j), (Sum.inl j, Sum.inl i)} :
      Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n))).card ≤ 2 := Finset.card_le_two
  exact (Finset.card_le_card hsub).trans (by omega)

lemma T_rr_subset (hn : 8 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inr i) (Sum.inr j)).edist p.1 p.2 = 2)) ⊆ ∅ := by
  rintro ⟨u, v⟩ hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hG3, hH2⟩ := hp
  simp only [Finset.notMem_empty]
  have hxy : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j := by
    intro h; exact hij (Sum.inr.inj h)
  obtain ⟨w, huw, hwv, hnotboth⟩ := two_path_cases hxy hG3 hH2
  have hn3 : 3 ≤ n := by omega
  rcases (AddE_adj_iff hxy u w).1 huw with hG1 | ⟨hu, hw⟩ | ⟨hu, hw⟩
  · rcases (AddE_adj_iff hxy w v).1 hwv with hG2 | ⟨hw', hv⟩ | ⟨hw', hv⟩
    · exact absurd ⟨hG1, hG2⟩ hnotboth
    · subst hw'
      subst hv
      exfalso
      have hle := CP_edist_inr_le_two (n := n) hn j u
      rw [SimpleGraph.edist_comm] at hle
      rw [hG3] at hle
      norm_num at hle
    · subst hw'
      subst hv
      exfalso
      have hle := CP_edist_inr_le_two (n := n) hn i u
      rw [SimpleGraph.edist_comm] at hle
      rw [hG3] at hle
      norm_num at hle
  · subst hu
    subst hw
    exfalso
    have hle := CP_edist_inr_le_two (n := n) hn i v
    rw [hG3] at hle
    norm_num at hle
  · subst hu
    subst hw
    exfalso
    have hle := CP_edist_inr_le_two (n := n) hn j v
    rw [hG3] at hle
    norm_num at hle

lemma T_rr_card_le_eight (hn : 8 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inr i) (Sum.inr j)).edist p.1 p.2 = 2)).card ≤ 8 := by
  have hsub := T_rr_subset (n := n) hn hij
  have h0 : (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inr i) (Sum.inr j)).edist p.1 p.2 = 2)).card ≤ 0 := by
    have := Finset.card_le_card hsub
    simpa using this
  omega

lemma T_ll_card_le_eight (hn : 8 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inl i) (Sum.inl j)).edist p.1 p.2 = 2)).card ≤ 8 := by
  let A : Finset (Fin n ⊕ Fin n) := {Sum.inl (i + 1), Sum.inl (i - 1)}
  let B : Finset (Fin n ⊕ Fin n) := {Sum.inl (j + 1), Sum.inl (j - 1)}
  let T : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
    (A ×ˢ ({Sum.inl j} : Finset (Fin n ⊕ Fin n))) ∪
    (({Sum.inl i} : Finset (Fin n ⊕ Fin n)) ×ˢ B) ∪
    (B ×ˢ ({Sum.inl i} : Finset (Fin n ⊕ Fin n))) ∪
    (({Sum.inl j} : Finset (Fin n ⊕ Fin n)) ×ˢ A)
  have hsub : (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inl i) (Sum.inl j)).edist p.1 p.2 = 2)) ⊆ T := by
    rintro p hp
    exact T_ll_subset hn hij hp
  have hA : A.card ≤ 2 := Finset.card_le_two
  have hB : B.card ≤ 2 := Finset.card_le_two
  have h1 : (A ×ˢ ({Sum.inl j} : Finset (Fin n ⊕ Fin n))).card ≤ 2 := by
    rw [Finset.card_product, Finset.card_singleton]
    simpa using hA
  have h2 : (({Sum.inl i} : Finset (Fin n ⊕ Fin n)) ×ˢ B).card ≤ 2 := by
    rw [Finset.card_product, Finset.card_singleton]
    simpa using hB
  have h3 : (B ×ˢ ({Sum.inl i} : Finset (Fin n ⊕ Fin n))).card ≤ 2 := by
    rw [Finset.card_product, Finset.card_singleton]
    simpa using hB
  have h4 : (({Sum.inl j} : Finset (Fin n ⊕ Fin n)) ×ˢ A).card ≤ 2 := by
    rw [Finset.card_product, Finset.card_singleton]
    simpa using hA
  have u1 := Finset.card_union_le
    (((A ×ˢ ({Sum.inl j} : Finset (Fin n ⊕ Fin n))) ∪
      (({Sum.inl i} : Finset (Fin n ⊕ Fin n)) ×ˢ B)) ∪
     (B ×ˢ ({Sum.inl i} : Finset (Fin n ⊕ Fin n))))
    (({Sum.inl j} : Finset (Fin n ⊕ Fin n)) ×ˢ A)
  have u2 := Finset.card_union_le
    ((A ×ˢ ({Sum.inl j} : Finset (Fin n ⊕ Fin n))) ∪
     (({Sum.inl i} : Finset (Fin n ⊕ Fin n)) ×ˢ B))
    (B ×ˢ ({Sum.inl i} : Finset (Fin n ⊕ Fin n)))
  have u3 := Finset.card_union_le
    (A ×ˢ ({Sum.inl j} : Finset (Fin n ⊕ Fin n)))
    (({Sum.inl i} : Finset (Fin n ⊕ Fin n)) ×ˢ B)
  exact (Finset.card_le_card hsub).trans (by linarith)

/-- The number of ordered pairs at old distance `3` whose distance drops to `2` is at
most `8`. -/
lemma T_card_le_eight (hn : 8 ≤ n) {x y : Fin n ⊕ Fin n} (hxy : x ≠ y) :
    (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2)).card ≤ 8 := by
  rcases x with i | i <;> rcases y with j | j
  · have hij : i ≠ j := by intro h; exact hxy (by simp [h])
    exact T_ll_card_le_eight hn hij
  · exact T_lr_card_le_eight hn
  · rw [AddE_comm]
    exact T_lr_card_le_eight (n := n) hn (i := j) (j := i)
  · have hij : i ≠ j := by intro h; exact hxy (by simp [h])
    exact T_rr_card_le_eight hn hij

/-! ## Summation helpers -/

/-- Sum of the indicator of a single ordered pair over all ordered pairs. -/
lemma sum_pair_indicator_prod (a b : Fin n ⊕ Fin n) (c : ℚ) :
    (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      (if p.1 = a ∧ p.2 = b then c else 0)) = c := by
  have h : ∀ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      (if p.1 = a ∧ p.2 = b then c else 0) = (if p = (a, b) then c else 0) := by
    intro p
    by_cases hp : p = (a, b)
    · subst hp; simp
    · simp only [hp, if_false]
      by_cases h1 : p.1 = a
      · by_cases h2 : p.2 = b
        · exact absurd (Prod.ext h1 h2) hp
        · simp [h1, h2]
      · simp [h1]
  rw [Finset.sum_congr rfl (fun p _ => h p)]
  exact Fintype.sum_ite_eq' (a, b) (fun _ => c)

lemma sum_pair_indicator (a b : Fin n ⊕ Fin n) (c : ℚ) :
    (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
      (if u = a ∧ v = b then c else 0)) = c := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  exact sum_pair_indicator_prod a b c

/-- Summing over `univ.erase a` is the same as summing over `univ`, provided the
diagonal value at `a` vanishes. -/
lemma sum_erase_eq_sum_of_diag {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℚ) (a : α) (h : f a = 0) :
    ∑ v ∈ (Finset.univ : Finset α).erase a, f v = ∑ v, f v := by
  have h' := Finset.sum_erase_add (Finset.univ : Finset α) f (Finset.mem_univ a)
  rw [h, add_zero] at h'
  exact h'

/-- The closeness difference is the sum of the pointwise weight differences. -/
lemma closeness_sub_eq_sum (x y : Fin n ⊕ Fin n) :
    closeness (AddE x y) - closeness (CP n) =
      ∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
        (weight ((AddE x y).edist p.1 p.2) - weight ((CP n).edist p.1 p.2)) := by
  have h : closeness (AddE x y) - closeness (CP n) =
      ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
        (weight ((AddE x y).edist u v) - weight ((CP n).edist u v)) := by
    simp only [closeness]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_sub_distrib]
    rw [sum_erase_eq_sum_of_diag (fun v => weight ((AddE x y).edist u v) -
      weight ((CP n).edist u v)) u]
    simp [edist_self]
  rw [h, ← Finset.sum_product', Finset.univ_product_univ]

/-- Sum of an indicator of a decidable predicate. -/
lemma sum_cond_indicator (P : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) → Prop)
    [DecidablePred P] (c : ℚ) :
    (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n), (if P p then c else 0)) =
      ((Finset.univ.filter P).card : ℚ) * c := by
  have hcard : ((Finset.univ.filter P).card : ℚ) =
      ∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n), (if P p then (1 : ℚ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hcard, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : P p <;> simp [h]

/-- Evaluation of the sum of the pointwise weights used in the gain bounds. -/
lemma sum_weight_rhs (x y : Fin n ⊕ Fin n) :
    (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      ((if p.1 = x ∧ p.2 = y then (3 / 8 : ℚ) else 0) +
       (if p.1 = y ∧ p.2 = x then (3 / 8 : ℚ) else 0) +
       (if (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2 then (1 / 8 : ℚ) else 0))) =
      (3 / 8 : ℚ) + 3 / 8 +
        ((Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
          (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2)).card : ℚ) * (1 / 8) := by
  have hA : (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      (if p.1 = x ∧ p.2 = y then (3 / 8 : ℚ) else 0)) = 3 / 8 :=
    sum_pair_indicator_prod x y (3 / 8)
  have hB : (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      (if p.1 = y ∧ p.2 = x then (3 / 8 : ℚ) else 0)) = 3 / 8 :=
    sum_pair_indicator_prod y x (3 / 8)
  have hC : (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      (if (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2 then (1 / 8 : ℚ) else 0)) =
      ((Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
        (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2)).card : ℚ) * (1 / 8) :=
    sum_cond_indicator _ (1 / 8)
  calc (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      ((if p.1 = x ∧ p.2 = y then (3 / 8 : ℚ) else 0) +
       (if p.1 = y ∧ p.2 = x then (3 / 8 : ℚ) else 0) +
       (if (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2 then (1 / 8 : ℚ) else 0)))
      = (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
          (if p.1 = x ∧ p.2 = y then (3 / 8 : ℚ) else 0)) +
        (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
          (if p.1 = y ∧ p.2 = x then (3 / 8 : ℚ) else 0)) +
        (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
          (if (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2 then (1 / 8 : ℚ) else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (3 / 8 : ℚ) + 3 / 8 +
        ((Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
          (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2)).card : ℚ) * (1 / 8) := by
        rw [hA, hB, hC]

/-- Exact closeness gain when the added edge joins two vertices at distance `3`. -/
lemma closeness_add_eq_of_edist_three (hn : 8 ≤ n) {x y : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (hd : (CP n).edist x y = 3) :
    closeness (AddE x y) - closeness (CP n) =
      (3 / 8 : ℚ) + 3 / 8 +
        ((Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
          (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2)).card : ℚ) * (1 / 8) := by
  have hdiff := closeness_sub_eq_sum (n := n) x y
  rw [hdiff]
  trans ∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      ((if p.1 = x ∧ p.2 = y then (3 / 8 : ℚ) else 0) +
       (if p.1 = y ∧ p.2 = x then (3 / 8 : ℚ) else 0) +
       (if (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2 then (1 / 8 : ℚ) else 0))
  · apply Finset.sum_congr rfl
    intro p _
    exact le_antisymm (weight_diff_le hn hxy (u := p.1) (v := p.2))
      (weight_diff_ge_of_edist_three hxy hd (u := p.1) (v := p.2))
  · exact sum_weight_rhs x y

/-- Upper bound for the closeness gain of adding any edge. -/
lemma closeness_add_le_seven (hn : 8 ≤ n) {x y : Fin n ⊕ Fin n} (hxy : x ≠ y) :
    closeness (AddE x y) ≤ closeness (CP n) + 7 / 4 := by
  have hdiff := closeness_sub_eq_sum (n := n) x y
  have hle : (∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
      (weight ((AddE x y).edist p.1 p.2) - weight ((CP n).edist p.1 p.2))) ≤
      ∑ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
        ((if p.1 = x ∧ p.2 = y then (3 / 8 : ℚ) else 0) +
         (if p.1 = y ∧ p.2 = x then (3 / 8 : ℚ) else 0) +
         (if (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2 then (1 / 8 : ℚ) else 0)) :=
    Finset.sum_le_sum fun p _ => weight_diff_le hn hxy (u := p.1) (v := p.2)
  have hT : (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2)).card ≤ 8 :=
    T_card_le_eight hn hxy
  have hTq : ((Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE x y).edist p.1 p.2 = 2)).card : ℚ) ≤ 8 := by
    exact_mod_cast hT
  rw [sum_weight_rhs] at hle
  linarith

/-! ## The extremal edge `L₀L₄` -/

lemma CP_edist_e0_f0 (hn : 8 ≤ n) : (CP n).edist (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n)) = 3 :=
  CP_edist_ll_three hn (by rw [cdist_zero_four hn]; norm_num)

/-- The eight ordered pairs whose distance drops from `3` to `2` when `L₀L₄` is added. -/
def E (n : ℕ) [NeZero n] : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
  {(Sum.inl (0 : Fin n), Sum.inl (3 : Fin n)),
   (Sum.inl (0 : Fin n), Sum.inl (5 : Fin n)),
   (Sum.inl (1 : Fin n), Sum.inl (4 : Fin n)),
   (Sum.inl (-1 : Fin n), Sum.inl (4 : Fin n)),
   (Sum.inl (3 : Fin n), Sum.inl (0 : Fin n)),
   (Sum.inl (5 : Fin n), Sum.inl (0 : Fin n)),
   (Sum.inl (4 : Fin n), Sum.inl (1 : Fin n)),
   (Sum.inl (4 : Fin n), Sum.inl (-1 : Fin n))}

lemma E_card (hn : 8 ≤ n) : (E n).card = 8 := by
  have hn0 : 0 < n := by omega
  have h1n : 1 < n := by omega
  have h3n : 3 < n := by omega
  have h4n : 4 < n := by omega
  have h5n : 5 < n := by omega
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have h' : 0 % n = 1 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt h1n] at h'
    omega
  have h03 : (0 : Fin n) ≠ 3 := by
    intro h
    have h' : 0 % n = 3 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt h3n] at h'
    omega
  have h04 : (0 : Fin n) ≠ 4 := by
    intro h
    have h' : 0 % n = 4 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt h4n] at h'
    omega
  have h05 : (0 : Fin n) ≠ 5 := by
    intro h
    have h' : 0 % n = 5 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt h5n] at h'
    omega
  have h13 : (1 : Fin n) ≠ 3 := by
    intro h
    have h' : 1 % n = 3 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt h3n] at h'
    omega
  have h14 : (1 : Fin n) ≠ 4 := by
    intro h
    have h' : 1 % n = 4 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt h4n] at h'
    omega
  have h15 : (1 : Fin n) ≠ 5 := by
    intro h
    have h' : 1 % n = 5 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt h5n] at h'
    omega
  have h34 : (3 : Fin n) ≠ 4 := by
    intro h
    have h' : 3 % n = 4 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h3n, Nat.mod_eq_of_lt h4n] at h'
    omega
  have h35 : (3 : Fin n) ≠ 5 := by
    intro h
    have h' : 3 % n = 5 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h3n, Nat.mod_eq_of_lt h5n] at h'
    omega
  have h45 : (4 : Fin n) ≠ 5 := by
    intro h
    have h' : 4 % n = 5 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h4n, Nat.mod_eq_of_lt h5n] at h'
    omega
  have hneg : ((-1 : Fin n)).val = n - 1 := val_neg_one (by omega)
  have hm1n : (-1 : Fin n) ≠ 0 := by
    intro h
    have h' : n - 1 = 0 := by
      have := congrArg Fin.val h
      rw [hneg] at this
      simpa using this
    omega
  have hm11 : (-1 : Fin n) ≠ 1 := by
    intro h
    have h' : n - 1 = 1 := by
      have := congrArg Fin.val h
      rw [hneg] at this
      simpa [Nat.mod_eq_of_lt h1n] using this
    omega
  have hm13 : (-1 : Fin n) ≠ 3 := by
    intro h
    have h' : n - 1 = 3 := by
      have := congrArg Fin.val h
      rw [hneg] at this
      simpa [Nat.mod_eq_of_lt h3n] using this
    omega
  have hm14 : (-1 : Fin n) ≠ 4 := by
    intro h
    have h' : n - 1 = 4 := by
      have := congrArg Fin.val h
      rw [hneg] at this
      simpa [Nat.mod_eq_of_lt h4n] using this
    omega
  have hm15 : (-1 : Fin n) ≠ 5 := by
    intro h
    have h' : n - 1 = 5 := by
      have := congrArg Fin.val h
      rw [hneg] at this
      simpa [Nat.mod_eq_of_lt h5n] using this
    omega
  simp [E, h01, h03, h04, h05, h13, h14, h15, h34, h35, h45,
    Ne.symm h01, Ne.symm h03, Ne.symm h04, Ne.symm h05, Ne.symm h13, Ne.symm h14,
    Ne.symm h15, Ne.symm h34, Ne.symm h35, Ne.symm h45,
    hm1n, hm11, hm13, hm14, hm15,
    Ne.symm hm1n, Ne.symm hm11, Ne.symm hm13, Ne.symm hm14, Ne.symm hm15]

lemma E_old (hn : 8 ≤ n) : ∀ p ∈ E n, (CP n).edist p.1 p.2 = 3 := by
  intro p hp
  simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CP_edist_ll_three hn (by rw [cdist_zero_three (by omega)])
  · exact CP_edist_ll_three hn (cdist_zero_five_ge_three hn)
  · exact CP_edist_ll_three hn (by rw [cdist_one_four hn])
  · exact CP_edist_ll_three hn (cdist_neg_one_four_ge_three hn)
  · exact CP_edist_ll_three hn (by rw [cdist_comm, cdist_zero_three (by omega)])
  · exact CP_edist_ll_three hn (by rw [cdist_comm]; exact cdist_zero_five_ge_three hn)
  · exact CP_edist_ll_three hn (by rw [cdist_comm, cdist_one_four hn])
  · exact CP_edist_ll_three hn (by rw [cdist_comm]; exact cdist_neg_one_four_ge_three hn)

/-- Adjacency in `CP` for the short cycle steps used below. -/
lemma CP_adj_four_three (hn : 8 ≤ n) :
    (CP n).Adj (Sum.inl (4 : Fin n)) (Sum.inl (3 : Fin n)) := by
  apply CP_adj_ll.2
  rw [← cdist_eq_one_iff]
  rw [cdist_comm]
  have h := cdist_self_succ (n := n) (by omega : 3 ≤ n) (3 : Fin n)
  rwa [three_add_one_eq (by omega : 5 ≤ n)] at h

lemma CP_adj_four_five (hn : 8 ≤ n) :
    (CP n).Adj (Sum.inl (4 : Fin n)) (Sum.inl (5 : Fin n)) := by
  apply CP_adj_ll.2
  rw [← cdist_eq_one_iff]
  have h := cdist_self_succ (n := n) (by omega : 3 ≤ n) (4 : Fin n)
  rwa [four_add_one_eq (by omega : 6 ≤ n)] at h

lemma CP_adj_one_zero (hn : 8 ≤ n) :
    (CP n).Adj (Sum.inl (1 : Fin n)) (Sum.inl (0 : Fin n)) := by
  apply CP_adj_ll.2
  rw [← cdist_eq_one_iff]
  simpa using cdist_self_pred (n := n) (by omega : 3 ≤ n) (1 : Fin n)

lemma CP_adj_neg_one_zero (hn : 8 ≤ n) :
    (CP n).Adj (Sum.inl (-1 : Fin n)) (Sum.inl (0 : Fin n)) := by
  apply CP_adj_ll.2
  rw [← cdist_eq_one_iff]
  rw [cdist_comm]
  simpa using cdist_self_pred (n := n) (by omega : 3 ≤ n) (0 : Fin n)

lemma fin_nat_ne {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    Fin.ofNat n a ≠ Fin.ofNat n b := by
  intro h
  have h' : a % n = b % n := by
    simpa [Fin.ofNat] using congrArg Fin.val h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact hab h'

lemma fin_neg_one_ne_nat {a : ℕ} (ha : a < n) (ha1 : a ≠ n - 1) :
    (-1 : Fin n) ≠ Fin.ofNat n a := by
  intro h
  have h' : ((-1 : Fin n)).val = (Fin.ofNat n a).val := congrArg Fin.val h
  rw [val_neg_one (by omega)] at h'
  simp only [Fin.ofNat] at h'
  rw [Nat.mod_eq_of_lt ha] at h'
  exact ha1 h'.symm

lemma fin_nat_ne_neg_one {a : ℕ} (ha : a < n) (ha1 : a ≠ n - 1) :
    Fin.ofNat n a ≠ (-1 : Fin n) :=
  (fin_neg_one_ne_nat ha ha1).symm

lemma inl_ne_inl {a b : Fin n} (h : a ≠ b) :
    (Sum.inl a : Fin n ⊕ Fin n) ≠ Sum.inl b := fun hh => h (Sum.inl.inj hh)

lemma fin_zero_ne_four (hn : 8 ≤ n) : (0 : Fin n) ≠ 4 :=
  fin_nat_ne (n := n) (a := 0) (b := 4) (by omega) (by omega) (by norm_num)

lemma e0_ne_f0 (hn : 8 ≤ n) :
    (Sum.inl (0 : Fin n) : Fin n ⊕ Fin n) ≠ Sum.inl (4 : Fin n) :=
  inl_ne_inl (fin_zero_ne_four hn)

lemma AddE_e0_adj_added (hn : 8 ≤ n) :
    (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n)) :=
  (AddE_adj_iff (e0_ne_f0 hn) (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).2
    (Or.inr (Or.inl ⟨rfl, rfl⟩))

lemma AddE_e0_edist_two {u v c : Fin n ⊕ Fin n}
    (h1 : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj u c) (h2 : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj c v)
    (hne : u ≠ v) (hnon : ¬ (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj u v) :
    (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).edist u v = 2 :=
  le_antisymm (edist_le_two h1 h2) (two_le_edist hne hnon)

lemma AddE_e0_not_adj (hn : 8 ≤ n) {a b : Fin n} (hcdist : 3 ≤ cdist a b)
    (hne1 : ¬ (a = 0 ∧ b = 4)) (hne2 : ¬ (a = 4 ∧ b = 0)) :
    ¬ (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl a) (Sum.inl b) := by
  intro h
  rcases (AddE_adj_iff (e0_ne_f0 hn) (Sum.inl a) (Sum.inl b)).1 h with hCP | h1 | h1
  · have hc : cdist a b = 1 := (cdist_eq_one_iff a b).2 hCP
    omega
  · exact hne1 ⟨Sum.inl.inj h1.1, Sum.inl.inj h1.2⟩
  · exact hne2 ⟨Sum.inl.inj h1.1, Sum.inl.inj h1.2⟩

lemma E_new (hn : 8 ≤ n) : ∀ p ∈ E n, (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).edist p.1 p.2 = 2 := by
  have hn0 : 0 < n := by omega
  have h1n : 1 < n := by omega
  have h3n : 3 < n := by omega
  have h4n : 4 < n := by omega
  have h5n : 5 < n := by omega
  have h04 : (0 : Fin n) ≠ 4 := by
    intro h
    have h' : 0 % n = 4 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt h4n] at h'
    omega
  have h10 : (1 : Fin n) ≠ 0 := by
    intro h
    have h' : 1 % n = 0 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt hn0] at h'
    omega
  have h14 : (1 : Fin n) ≠ 4 := by
    intro h
    have h' : 1 % n = 4 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt h4n] at h'
    omega
  have h30 : (3 : Fin n) ≠ 0 := by
    intro h
    have h' : 3 % n = 0 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h3n, Nat.mod_eq_of_lt hn0] at h'
    omega
  have h34 : (3 : Fin n) ≠ 4 := by
    intro h
    have h' : 3 % n = 4 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h3n, Nat.mod_eq_of_lt h4n] at h'
    omega
  have h50 : (5 : Fin n) ≠ 0 := by
    intro h
    have h' : 5 % n = 0 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h5n, Nat.mod_eq_of_lt hn0] at h'
    omega
  have h54 : (5 : Fin n) ≠ 4 := by
    intro h
    have h' : 5 % n = 4 % n := by simpa using congrArg Fin.val h
    rw [Nat.mod_eq_of_lt h5n, Nat.mod_eq_of_lt h4n] at h'
    omega
  have h40 : (4 : Fin n) ≠ 0 := h04.symm
  have hneg : ((-1 : Fin n)).val = n - 1 := val_neg_one (by omega)
  have hm10 : (-1 : Fin n) ≠ 0 := by
    intro h
    have h' : n - 1 = 0 := by
      have := congrArg Fin.val h
      rw [hneg] at this
      simpa using this
    omega
  have hm14 : (-1 : Fin n) ≠ 4 := by
    intro h
    have h' : n - 1 = 4 := by
      have := congrArg Fin.val h
      rw [hneg] at this
      simpa [Nat.mod_eq_of_lt h4n] using this
    omega
  have hm13 : (-1 : Fin n) ≠ 3 := by
    intro h
    have h' : n - 1 = 3 := by
      have := congrArg Fin.val h
      rw [hneg] at this
      simpa [Nat.mod_eq_of_lt h3n] using this
    omega
  have h43 : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (4 : Fin n)) (Sum.inl (3 : Fin n)) :=
    (CP_le_AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))) (CP_adj_four_three hn)
  have h45 : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (4 : Fin n)) (Sum.inl (5 : Fin n)) :=
    (CP_le_AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))) (CP_adj_four_five hn)
  have h10a : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (1 : Fin n)) (Sum.inl (0 : Fin n)) :=
    (CP_le_AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))) (CP_adj_one_zero hn)
  have hm10a : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (-1 : Fin n)) (Sum.inl (0 : Fin n)) :=
    (CP_le_AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))) (CP_adj_neg_one_zero hn)
  have h34a : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (3 : Fin n)) (Sum.inl (4 : Fin n)) :=
    (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).adj_symm h43
  have h54a : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (5 : Fin n)) (Sum.inl (4 : Fin n)) :=
    (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).adj_symm h45
  have h01a : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (0 : Fin n)) (Sum.inl (1 : Fin n)) :=
    (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).adj_symm h10a
  have h0m1a : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (0 : Fin n)) (Sum.inl (-1 : Fin n)) :=
    (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).adj_symm hm10a
  have hadd : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n)) := AddE_e0_adj_added hn
  have hadd' : (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).Adj (Sum.inl (4 : Fin n)) (Sum.inl (0 : Fin n)) :=
    (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).adj_symm hadd
  intro p hp
  simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact AddE_e0_edist_two (u := Sum.inl (0 : Fin n)) (v := Sum.inl (3 : Fin n)) (c := Sum.inl (4 : Fin n))
      hadd h43 (inl_ne_inl (fin_nat_ne (n := n) (a := 0) (b := 3) (by omega) (by omega) (by norm_num)))
      (AddE_e0_not_adj hn (by rw [cdist_zero_three (by omega)])
        (by rintro ⟨-, h⟩; exact h34 h) (by rintro ⟨h, -⟩; exact h04 h))
  · exact AddE_e0_edist_two (u := Sum.inl (0 : Fin n)) (v := Sum.inl (5 : Fin n)) (c := Sum.inl (4 : Fin n))
      hadd h45 (inl_ne_inl (fin_nat_ne (n := n) (a := 0) (b := 5) (by omega) (by omega) (by norm_num)))
      (AddE_e0_not_adj hn (cdist_zero_five_ge_three hn)
        (by rintro ⟨-, h⟩; exact h54 h) (by rintro ⟨h, -⟩; exact h04 h))
  · exact AddE_e0_edist_two (u := Sum.inl (1 : Fin n)) (v := Sum.inl (4 : Fin n)) (c := Sum.inl (0 : Fin n))
      h10a hadd (inl_ne_inl (fin_nat_ne (n := n) (a := 1) (b := 4) (by omega) (by omega) (by norm_num)))
      (AddE_e0_not_adj hn (by rw [cdist_one_four hn])
        (by rintro ⟨h, -⟩; exact h10 h) (by rintro ⟨h, -⟩; exact h14 h))
  · exact AddE_e0_edist_two (u := Sum.inl (-1 : Fin n)) (v := Sum.inl (4 : Fin n)) (c := Sum.inl (0 : Fin n))
      hm10a hadd (inl_ne_inl (fin_neg_one_ne_nat (n := n) (a := 4) (by omega) (by omega)))
      (AddE_e0_not_adj hn (cdist_neg_one_four_ge_three hn)
        (by rintro ⟨h, -⟩; exact hm10 h) (by rintro ⟨h, -⟩; exact hm14 h))
  · exact AddE_e0_edist_two (u := Sum.inl (3 : Fin n)) (v := Sum.inl (0 : Fin n)) (c := Sum.inl (4 : Fin n))
      h34a hadd' (inl_ne_inl (fin_nat_ne (n := n) (a := 3) (b := 0) (by omega) (by omega) (by norm_num)))
      (AddE_e0_not_adj hn (by rw [cdist_comm, cdist_zero_three (by omega)])
        (by rintro ⟨h, -⟩; exact h30 h) (by rintro ⟨h, -⟩; exact h34 h))
  · exact AddE_e0_edist_two (u := Sum.inl (5 : Fin n)) (v := Sum.inl (0 : Fin n)) (c := Sum.inl (4 : Fin n))
      h54a hadd' (inl_ne_inl (fin_nat_ne (n := n) (a := 5) (b := 0) (by omega) (by omega) (by norm_num)))
      (AddE_e0_not_adj hn (by rw [cdist_comm]; exact cdist_zero_five_ge_three hn)
        (by rintro ⟨h, -⟩; exact h50 h) (by rintro ⟨h, -⟩; exact h54 h))
  · exact AddE_e0_edist_two (u := Sum.inl (4 : Fin n)) (v := Sum.inl (1 : Fin n)) (c := Sum.inl (0 : Fin n))
      hadd' h01a (inl_ne_inl (fin_nat_ne (n := n) (a := 4) (b := 1) (by omega) (by omega) (by norm_num)))
      (AddE_e0_not_adj hn (by rw [cdist_comm, cdist_one_four hn])
        (by rintro ⟨h, -⟩; exact h40 h) (by rintro ⟨-, h⟩; exact h10 h))
  · exact AddE_e0_edist_two (u := Sum.inl (4 : Fin n)) (v := Sum.inl (-1 : Fin n)) (c := Sum.inl (0 : Fin n))
      hadd' h0m1a (inl_ne_inl (fin_nat_ne_neg_one (n := n) (a := 4) (by omega) (by omega)))
      (AddE_e0_not_adj hn (by rw [cdist_comm]; exact cdist_neg_one_four_ge_three hn)
        (by rintro ⟨h, -⟩; exact h40 h) (by rintro ⟨-, h⟩; exact hm10 h))
lemma T_card_ge_eight (hn : 8 ≤ n) :
    8 ≤ (Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).edist p.1 p.2 = 2)).card := by
  have hsub : E n ⊆ Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).edist p.1 p.2 = 2) := by
    intro p hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, E_old hn p hp, E_new hn p hp⟩
  have h := Finset.card_le_card hsub
  rw [E_card hn] at h
  exact h

lemma closeness_add_e0_ge (hn : 8 ≤ n) :
    closeness (CP n) + 7 / 4 ≤ closeness (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))) := by
  have hxy : (Sum.inl (0 : Fin n) : Fin n ⊕ Fin n) ≠ (Sum.inl (4 : Fin n) : Fin n ⊕ Fin n) :=
    e0_ne_f0 hn
  have hd := CP_edist_e0_f0 hn
  have hEq := closeness_add_eq_of_edist_three hn hxy hd
  have hT := T_card_ge_eight hn
  have hTq : (8 : ℚ) ≤ ((Finset.univ.filter (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) =>
      (CP n).edist p.1 p.2 = 3 ∧ (AddE (Sum.inl (0 : Fin n)) (Sum.inl (4 : Fin n))).edist p.1 p.2 = 2)).card : ℚ) := by
    exact_mod_cast hT
  linarith

/-- `additional` depends only on the closeness of `CP n` plus the maximal gain `7/4`. -/
lemma additional_eq (hn : 8 ≤ n) :
    additional (CP n) = ((closeness (CP n) + 7 / 4 : ℚ) : WithBot ℚ) := by
  rw [additional]
  refine le_antisymm ?_ ?_
  · apply Finset.sup_le
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      obtain ⟨huv, -⟩ := (compl_adj (CP n) u v).1 he
      exact WithBot.coe_le_coe.2 (closeness_add_le_seven hn huv)
  · have hmem : s(Sum.inl (0 : Fin n), Sum.inl (4 : Fin n)) ∈ (CP n)ᶜ.edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      refine (compl_adj (CP n) _ _).2 ⟨?_, ?_⟩
      · intro h
        exact fin_zero_ne_four hn (Sum.inl.inj h)
      · intro h
        have hc : cdist (0 : Fin n) (4 : Fin n) = 1 :=
          (cdist_eq_one_iff (0 : Fin n) (4 : Fin n)).2 (CP_adj_ll.1 h)
        rw [cdist_zero_four hn] at hc
        norm_num at hc
    have hle := Finset.le_sup (s := (CP n)ᶜ.edgeFinset)
      (f := fun e => ((closeness (CP n ⊔ fromEdgeSet {e}) : ℚ) : WithBot ℚ)) hmem
    refine le_trans (WithBot.coe_le_coe.2 (closeness_add_e0_ge hn)) ?_
    exact hle

end Dangalchev2026


open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) (hn : 8 ≤ n) :
    additional (compPrism (cycleGraph n)) =
      (((9 * (n : ℚ) ^ 2 + 3 * n + 14) / 8 : ℚ) : WithBot ℚ) := by
  haveI : NeZero n := ⟨by omega⟩
  have hadd := Dangalchev2026.additional_eq (n := n) hn
  have hC : Dangalchev2026.closeness (Dangalchev2026.CP n) =
      (9 * (n : ℚ) ^ 2 + 3 * n) / 8 := Dangalchev2026.thm12 n (by omega)
  rw [hadd, hC]
  congr 1
  ring

namespace Dangalchev2026

open SimpleGraph in
/-- The namespaced form of `solution`, matching the target statement. -/
theorem solution (n : ℕ) (hn : 8 ≤ n) :
    additional (compPrism (cycleGraph n)) =
      (((9 * (n : ℚ) ^ 2 + 3 * n + 14) / 8 : ℚ) : WithBot ℚ) :=
  _root_.solution n hn

end Dangalchev2026
