-- Prove2me | solution 1 for Dangalchev2026.thm10
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T16:12:59.53724+00:00
-- url     : https://prove2.me/submissions/1e92bda7-94b7-4fba-96a9-104c203df834

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_5f.hex_13.Thm_Dangalchev2026_thm9
import Theorems.hex_df.hex_d6.Thm_Dangalchev2026_path_prism_residual_5
import Theorems.hex_70.hex_e1.Thm_Dangalchev2026_path_prism_residual_6
import Mathlib

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

abbrev G (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) := compPrism (pathGraph n)

abbrev L {n : ℕ} (i : Fin n) : Fin n ⊕ Fin n := Sum.inl i
abbrev R {n : ℕ} (i : Fin n) : Fin n ⊕ Fin n := Sum.inr i

lemma ne_L {x y : Fin n} (h : x ≠ y) : (L x : Fin n ⊕ Fin n) ≠ L y :=
  fun hh => h (Sum.inl.inj hh)
lemma ne_R {x y : Fin n} (h : x ≠ y) : (R x : Fin n ⊕ Fin n) ≠ R y :=
  fun hh => h (Sum.inr.inj hh)

abbrev AdjP {n : ℕ} (i j : Fin n) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val
abbrev TwoP {n : ℕ} (i j : Fin n) : Prop := i.val + 2 = j.val ∨ j.val + 2 = i.val

lemma adj_LL {i j : Fin n} :
    (G n).Adj (L i) (L j) ↔ AdjP i j := by
  simp [G, compPrism, prismAdj, pathGraph_adj, AdjP]

lemma adj_LR {i j : Fin n} : (G n).Adj (L i) (R j) ↔ i = j := by
  simp [G, compPrism, prismAdj]

lemma adj_RL {i j : Fin n} : (G n).Adj (R i) (L j) ↔ i = j := by
  simp [G, compPrism, prismAdj]

lemma adj_RR {i j : Fin n} :
    (G n).Adj (R i) (R j) ↔ i ≠ j ∧ ¬ AdjP i j := by
  simp [G, compPrism, prismAdj, pathGraph_adj, AdjP]

lemma weight_zero : weight (0 : ℕ∞) = 1 := by norm_num [weight]
lemma weight_one : weight 1 = (1/2 : ℚ) := by norm_num [weight]
lemma weight_two : weight 2 = (1/4 : ℚ) := by norm_num [weight]
lemma weight_three : weight 3 = (1/8 : ℚ) := by norm_num [weight]
lemma weight_four : weight 4 = (1/16 : ℚ) := by norm_num [weight]
lemma weight_top : weight (⊤ : ℕ∞) = 0 := by simp [weight]

lemma weight_anti {d d' : ℕ∞} (h : d ≤ d') : weight d' ≤ weight d := by
  by_cases hd' : d' = ⊤
  · simp only [weight, hd', ↓reduceIte]
    split_ifs <;> positivity
  · have hd : d ≠ ⊤ := fun hd => hd' (top_unique (hd ▸ h))
    simp only [weight]
    rw [if_neg hd', if_neg hd]
    have hle : d.toNat ≤ d'.toNat := ENat.toNat_le_toNat h hd'
    have hpow : (2:ℚ) ^ d.toNat ≤ 2 ^ d'.toNat := pow_le_pow_right₀ (by norm_num) hle
    have h2a : (0:ℚ) < 2 ^ d.toNat := by positivity
    have h2b : (0:ℚ) < 2 ^ d'.toNat := by positivity
    have hinv : ((2:ℚ) ^ d'.toNat)⁻¹ ≤ ((2:ℚ) ^ d.toNat)⁻¹ := (inv_le_inv₀ h2b h2a).mpr hpow
    simpa [one_div, inv_pow] using hinv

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

/-- Arithmetic: a common path-neighbour of `i` and `j` forces `i = j`, adjacency or distance two. -/
lemma adjP_common {i j k : Fin n} (h1 : AdjP k i) (h2 : AdjP k j) :
    i = j ∨ AdjP i j ∨ TwoP i j := by
  unfold AdjP TwoP at *
  omega

lemma adjP_symm {i j : Fin n} : AdjP i j ↔ AdjP j i := by
  unfold AdjP; tauto

lemma not_adjP_symm {i j : Fin n} (h : ¬ AdjP j i) : ¬ AdjP i j :=
  fun hh => h (adjP_symm.2 hh)

lemma AdjP_of_val {i j : Fin n} (h : i.val + 1 = j.val) : AdjP i j := Or.inl h
lemma AdjP_of_val' {i j : Fin n} (h : j.val + 1 = i.val) : AdjP i j := Or.inr h

/-- There is a vertex not adjacent (in the path) to either of two distinct vertices at distance one. -/
lemma exists_third {i j : Fin n} (hn : 5 ≤ n) (hij : AdjP i j) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ ¬ AdjP k i ∧ ¬ AdjP k j := by
  have hij' : i.val + 1 = j.val ∨ j.val + 1 = i.val := hij
  rcases hij' with h | h
  · -- j = i+1
    by_cases h3 : i.val + 3 < n
    · refine ⟨⟨i.val + 3, h3⟩, ?_, ?_, ?_, ?_⟩
      · intro hh; have hv := congrArg Fin.val hh; rw [show (⟨i.val + 3, h3⟩ : Fin n).val = i.val + 3 from rfl] at hv; omega
      · intro hh; have hv := congrArg Fin.val hh; rw [show (⟨i.val + 3, h3⟩ : Fin n).val = i.val + 3 from rfl] at hv; omega
      · intro hh; unfold AdjP at hh; rw [show (⟨i.val + 3, h3⟩ : Fin n).val = i.val + 3 from rfl] at hh; omega
      · intro hh; unfold AdjP at hh; rw [show (⟨i.val + 3, h3⟩ : Fin n).val = i.val + 3 from rfl] at hh; omega
    · refine ⟨⟨i.val - 2, by omega⟩, ?_, ?_, ?_, ?_⟩
      · intro hh; have hv := congrArg Fin.val hh; rw [show (⟨i.val - 2, by omega⟩ : Fin n).val = i.val - 2 from rfl] at hv; omega
      · intro hh; have hv := congrArg Fin.val hh; rw [show (⟨i.val - 2, by omega⟩ : Fin n).val = i.val - 2 from rfl] at hv; omega
      · intro hh; unfold AdjP at hh; rw [show (⟨i.val - 2, by omega⟩ : Fin n).val = i.val - 2 from rfl] at hh; omega
      · intro hh; unfold AdjP at hh; rw [show (⟨i.val - 2, by omega⟩ : Fin n).val = i.val - 2 from rfl] at hh; omega
  · -- i = j+1
    by_cases h3 : 3 ≤ i.val
    · refine ⟨⟨i.val - 3, by omega⟩, ?_, ?_, ?_, ?_⟩
      · intro hh; have hv := congrArg Fin.val hh; rw [show (⟨i.val - 3, by omega⟩ : Fin n).val = i.val - 3 from rfl] at hv; omega
      · intro hh; have hv := congrArg Fin.val hh; rw [show (⟨i.val - 3, by omega⟩ : Fin n).val = i.val - 3 from rfl] at hv; omega
      · intro hh; unfold AdjP at hh; rw [show (⟨i.val - 3, by omega⟩ : Fin n).val = i.val - 3 from rfl] at hh; omega
      · intro hh; unfold AdjP at hh; rw [show (⟨i.val - 3, by omega⟩ : Fin n).val = i.val - 3 from rfl] at hh; omega
    · refine ⟨⟨i.val + 2, by omega⟩, ?_, ?_, ?_, ?_⟩
      · intro hh; have hv := congrArg Fin.val hh; rw [show (⟨i.val + 2, by omega⟩ : Fin n).val = i.val + 2 from rfl] at hv; omega
      · intro hh; have hv := congrArg Fin.val hh; rw [show (⟨i.val + 2, by omega⟩ : Fin n).val = i.val + 2 from rfl] at hv; omega
      · intro hh; unfold AdjP at hh; rw [show (⟨i.val + 2, by omega⟩ : Fin n).val = i.val + 2 from rfl] at hh; omega
      · intro hh; unfold AdjP at hh; rw [show (⟨i.val + 2, by omega⟩ : Fin n).val = i.val + 2 from rfl] at hh; omega

lemma edist_LL (i j : Fin n) :
    (G n).edist (L i) (L j) =
      if i = j then 0 else if AdjP i j then 1 else if TwoP i j then 2 else 3 := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij]
    by_cases hadj : AdjP i j
    · rw [if_pos hadj]
      exact edist_eq_one_iff_adj.2 (adj_LL.2 hadj)
    · rw [if_neg hadj]
      by_cases htwo : TwoP i j
      · rw [if_pos htwo]
        have hnadj : ¬ (G n).Adj (L i) (L j) := fun h => hadj (adj_LL.1 h)
        refine le_antisymm ?_ (two_le_edist (by simp [hij]) hnadj)
        rcases htwo with h | h
        · let k : Fin n := ⟨i.val + 1, by omega⟩
          have h1 : (G n).Adj (L i) (L k) := adj_LL.2 (Or.inl (by simp [k]))
          have h2 : (G n).Adj (L k) (L j) := adj_LL.2 (Or.inl (by simp [k]; omega))
          exact edist_le_two h1 h2
        · let k : Fin n := ⟨j.val + 1, by omega⟩
          have h1 : (G n).Adj (L i) (L k) := adj_LL.2 (Or.inr (by simp [k]; omega))
          have h2 : (G n).Adj (L k) (L j) := adj_LL.2 (Or.inr (by simp [k]))
          exact edist_le_two h1 h2
      · rw [if_neg htwo]
        have hnadj : ¬ (G n).Adj (L i) (L j) := fun h => hadj (adj_LL.1 h)
        have hgt : 2 < (G n).edist (L i) (L j) := by
          rw [two_lt_edist_iff]
          refine ⟨by simp [hij], hnadj, ?_⟩
          rw [← Set.not_nonempty_iff_eq_empty]
          rintro ⟨w, hw⟩
          rw [mem_commonNeighbors] at hw
          obtain ⟨h1, h2⟩ := hw
          rcases w with k | k
          · rw [adj_LL] at h1 h2
            rcases adjP_common (adjP_symm.1 h1) (adjP_symm.1 h2) with rfl | hadj' | htwo'
            · exact hij rfl
            · exact hadj hadj'
            · exact htwo htwo'
          · rw [adj_LR] at h1 h2
            exact hij (h1.trans h2.symm)
        refine le_antisymm ?_ (by rw [show (3:ℕ∞) = 2+1 by norm_num]; exact Order.add_one_le_of_lt hgt)
        exact edist_le_three (adj_LR.2 rfl) (adj_RR.2 ⟨hij, hadj⟩) (adj_RL.2 rfl)

lemma edist_LR (i j : Fin n) :
    (G n).edist (L i) (R j) = if i = j then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    exact edist_eq_one_iff_adj.2 (adj_LR.2 hij)
  · rw [if_neg hij]
    have hnadj : ¬ (G n).Adj (L i) (R j) := fun h => hij (adj_LR.1 h)
    have hne : (L i : Fin n ⊕ Fin n) ≠ R j := by simp [hij]
    refine le_antisymm ?_ (two_le_edist hne hnadj)
    by_cases hadj : AdjP i j
    · exact edist_le_two (adj_LL.2 hadj) (adj_LR.2 rfl)
    · exact edist_le_two (adj_LR.2 rfl) (adj_RR.2 ⟨hij, hadj⟩)

lemma edist_RL (i j : Fin n) :
    (G n).edist (R i) (L j) = if i = j then 1 else 2 := by
  rw [edist_comm, edist_LR]
  by_cases h : i = j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun hh => h hh.symm), if_neg h]

lemma edist_RR (hn : 5 ≤ n) (i j : Fin n) :
    (G n).edist (R i) (R j) = if i = j then 0 else if AdjP i j then 2 else 1 := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij]
    by_cases hadj : AdjP i j
    · rw [if_pos hadj]
      have hnadj : ¬ (G n).Adj (R i) (R j) := fun h => (adj_RR.1 h).2 hadj
      have hne : (R i : Fin n ⊕ Fin n) ≠ R j := by simp [hij]
      refine le_antisymm ?_ (two_le_edist hne hnadj)
      obtain ⟨k, hki, hkj, h1, h2⟩ := exists_third hn hadj
      exact edist_le_two (adj_RR.2 ⟨Ne.symm hki, not_adjP_symm h1⟩)
        (adj_RR.2 ⟨hkj, h2⟩)
    · rw [if_neg hadj]
      exact edist_eq_one_iff_adj.2 (adj_RR.2 ⟨hij, hadj⟩)

lemma delete_adj {H : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel H.Adj]
    (e : Sym2 (Fin n ⊕ Fin n)) (x y : Fin n ⊕ Fin n) :
    (H.deleteEdges {e}).Adj x y ↔ H.Adj x y ∧ s(x, y) ≠ e := by
  rw [SimpleGraph.deleteEdges_adj]
  simp

abbrev delM (i : Fin n) : SimpleGraph (Fin n ⊕ Fin n) := (G n).deleteEdges {s(L i, R i)}

lemma delM_adj_LL {i a b : Fin n} : (delM i).Adj (L a) (L b) ↔ AdjP a b := by
  rw [delM, delete_adj, adj_LL]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by simp [Sym2.eq_iff]⟩

lemma delM_adj_LR {i a b : Fin n} :
    (delM i).Adj (L a) (R b) ↔ a = b ∧ ¬ (a = i ∧ b = i) := by
  rw [delM, delete_adj, adj_LR]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hne (by simp)
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    subst h
    intro he
    exact hne (by simpa [Sym2.eq_iff] using he)

lemma delM_adj_RL {i a b : Fin n} :
    (delM i).Adj (R a) (L b) ↔ a = b ∧ ¬ (a = i ∧ b = i) := by
  rw [delM, delete_adj, adj_RL]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hne (by simp)
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    subst h
    intro he
    exact hne (by simpa [Sym2.eq_iff] using he)

lemma delM_adj_RR {i a b : Fin n} : (delM i).Adj (R a) (R b) ↔ a ≠ b ∧ ¬ AdjP a b := by
  rw [delM, delete_adj, adj_RR]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by simp [Sym2.eq_iff]⟩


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

/-- The charge for a deleted matching edge `L i -- R i`. -/
def deltaMatch {n : ℕ} (i : Fin n) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ
  | Sum.inl a, Sum.inl b =>
      if (a = i ∧ (i.val + 4 ≤ b.val ∨ b.val + 4 ≤ i.val)) ∨
         (b = i ∧ (i.val + 4 ≤ a.val ∨ a.val + 4 ≤ i.val)) then 1/16 else 0
  | Sum.inl a, Sum.inr b =>
      if a = i ∧ b = i then 7/16
      else if a = i ∧ b ≠ i ∧ ¬ AdjP i b then 1/8
      else if b = i ∧ AdjP a i then 1/8
      else 0
  | Sum.inr a, Sum.inl b =>
      if a = i ∧ b = i then 7/16
      else if a = i ∧ AdjP i b then 1/8
      else if b = i ∧ ¬ AdjP i a then 1/8
      else 0
  | Sum.inr _, Sum.inr _ => 0

lemma deltaMatch_self {i : Fin n} (u : Fin n ⊕ Fin n) : deltaMatch i u u = 0 := by
  rcases u with a | a
  · simp only [deltaMatch]
    by_cases h : a = i
    · subst h; norm_num
    · simp [h]
  · simp [deltaMatch]

open SimpleGraph
variable {n : ℕ}

lemma delM_LL_le_old {i a b : Fin n}
    (hch : ¬ ((a = i ∧ (i.val + 4 ≤ b.val ∨ b.val + 4 ≤ i.val)) ∨
              (b = i ∧ (i.val + 4 ≤ a.val ∨ a.val + 4 ≤ i.val)))) :
    (delM i).edist (L a) (L b) ≤ (G n).edist (L a) (L b) := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [edist_LL, if_neg hab]
    by_cases hadj : AdjP a b
    · rw [if_pos hadj]
      exact le_of_eq (edist_eq_one_iff_adj.2 (delM_adj_LL.2 hadj))
    · rw [if_neg hadj]
      by_cases htwo : TwoP a b
      · rw [if_pos htwo]
        rcases htwo with h | h
        · let k : Fin n := ⟨a.val + 1, by omega⟩
          have hk : (k:ℕ) = a.val + 1 := rfl
          have h1 : AdjP a k := Or.inl (by rw [hk] <;> omega)
          have h2 : AdjP k b := Or.inl (by rw [hk] <;> omega)
          exact edist_le_two (delM_adj_LL.2 h1) (delM_adj_LL.2 h2)
        · let k : Fin n := ⟨b.val + 1, by omega⟩
          have hk : (k:ℕ) = b.val + 1 := rfl
          have h1 : AdjP a k := Or.inr (by rw [hk] <;> omega)
          have h2 : AdjP k b := Or.inr (by rw [hk] <;> omega)
          exact edist_le_two (delM_adj_LL.2 h1) (delM_adj_LL.2 h2)
      · rw [if_neg htwo]
        have hnadj := hadj
        have hntwo := htwo
        unfold AdjP at hnadj
        unfold TwoP at hntwo
        by_cases hai : a = i
        · have hfar : ¬ (i.val + 4 ≤ b.val ∨ b.val + 4 ≤ i.val) := by
            intro hh; exact hch (Or.inl ⟨hai, hh⟩)
          rw [hai] at hnadj hntwo ⊢
          have hb3 : b.val = i.val + 3 ∨ i.val = b.val + 3 := by omega
          rcases hb3 with hb3 | hb3
          · let k1 : Fin n := ⟨i.val + 1, by omega⟩
            let k2 : Fin n := ⟨i.val + 2, by omega⟩
            have hk1 : (k1:ℕ) = i.val + 1 := rfl
            have hk2 : (k2:ℕ) = i.val + 2 := rfl
            have e1 : AdjP i k1 := Or.inl (by rw [hk1] <;> omega)
            have e2 : AdjP k1 k2 := Or.inl (by rw [hk1, hk2] <;> omega)
            have e3 : AdjP k2 b := Or.inl (by rw [hk2] <;> omega)
            exact edist_le_three (delM_adj_LL.2 e1) (delM_adj_LL.2 e2) (delM_adj_LL.2 e3)
          · let k1 : Fin n := ⟨i.val - 1, by omega⟩
            let k2 : Fin n := ⟨i.val - 2, by omega⟩
            have hk1 : (k1:ℕ) = i.val - 1 := rfl
            have hk2 : (k2:ℕ) = i.val - 2 := rfl
            have e1 : AdjP i k1 := Or.inr (by rw [hk1] <;> omega)
            have e2 : AdjP k1 k2 := Or.inr (by rw [hk1, hk2] <;> omega)
            have e3 : AdjP k2 b := Or.inr (by rw [hk2] <;> omega)
            exact edist_le_three (delM_adj_LL.2 e1) (delM_adj_LL.2 e2) (delM_adj_LL.2 e3)
        · by_cases hbi : b = i
          · have hfar : ¬ (i.val + 4 ≤ a.val ∨ a.val + 4 ≤ i.val) := by
              intro hh; exact hch (Or.inr ⟨hbi, hh⟩)
            rw [hbi] at hnadj hntwo ⊢
            have ha3 : a.val = i.val + 3 ∨ i.val = a.val + 3 := by omega
            rcases ha3 with ha3 | ha3
            · let k1 : Fin n := ⟨a.val - 1, by omega⟩
              let k2 : Fin n := ⟨a.val - 2, by omega⟩
              have hk1 : (k1:ℕ) = a.val - 1 := rfl
              have hk2 : (k2:ℕ) = a.val - 2 := rfl
              have e1 : AdjP a k1 := Or.inr (by rw [hk1] <;> omega)
              have e2 : AdjP k1 k2 := Or.inr (by rw [hk1, hk2] <;> omega)
              have e3 : AdjP k2 i := Or.inr (by rw [hk2] <;> omega)
              exact edist_le_three (delM_adj_LL.2 e1) (delM_adj_LL.2 e2) (delM_adj_LL.2 e3)
            · let k1 : Fin n := ⟨a.val + 1, by omega⟩
              let k2 : Fin n := ⟨a.val + 2, by omega⟩
              have hk1 : (k1:ℕ) = a.val + 1 := rfl
              have hk2 : (k2:ℕ) = a.val + 2 := rfl
              have e1 : AdjP a k1 := Or.inl (by rw [hk1] <;> omega)
              have e2 : AdjP k1 k2 := Or.inl (by rw [hk1, hk2] <;> omega)
              have e3 : AdjP k2 i := Or.inl (by rw [hk2] <;> omega)
              exact edist_le_three (delM_adj_LL.2 e1) (delM_adj_LL.2 e2) (delM_adj_LL.2 e3)
          · have h1 : (delM i).Adj (L a) (R a) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hai h⟩
            have h2 : (delM i).Adj (R a) (R b) := delM_adj_RR.2 ⟨hab, hadj⟩
            have h3 : (delM i).Adj (R b) (L b) := delM_adj_RL.2 ⟨rfl, by rintro ⟨h, _⟩; exact hbi h⟩
            exact edist_le_three h1 h2 h3

lemma delM_LL_walk_four {i a b : Fin n}
    (hch : (a = i ∧ (i.val + 4 ≤ b.val ∨ b.val + 4 ≤ i.val)) ∨
           (b = i ∧ (i.val + 4 ≤ a.val ∨ a.val + 4 ≤ i.val))) :
    (delM i).edist (L a) (L b) ≤ 4 := by
  rcases hch with ⟨hai, hfar⟩ | ⟨hbi, hfar⟩
  · rw [hai] at ⊢
    rcases hfar with hfar | hfar
    · let k : Fin n := ⟨i.val + 1, by omega⟩
      have hk : (k:ℕ) = i.val + 1 := rfl
      have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
      have hkb : k ≠ b := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
      have hnadj : ¬ AdjP k b := by
        intro hh; have hv : k.val + 1 = b.val ∨ b.val + 1 = k.val := hh
        rw [hk] at hv <;> omega
      have e1 : (delM i).Adj (L i) (L k) := delM_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
      have e2 : (delM i).Adj (L k) (R k) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hki h⟩
      have e3 : (delM i).Adj (R k) (R b) := delM_adj_RR.2 ⟨hkb, hnadj⟩
      have e4 : (delM i).Adj (R b) (L b) := delM_adj_RL.2 ⟨rfl, by rintro ⟨h, _⟩; omega⟩
      exact edist_le_four e1 e2 e3 e4
    · let k : Fin n := ⟨i.val - 1, by omega⟩
      have hk : (k:ℕ) = i.val - 1 := rfl
      have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
      have hkb : k ≠ b := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
      have hnadj : ¬ AdjP k b := by
        intro hh; have hv : k.val + 1 = b.val ∨ b.val + 1 = k.val := hh
        rw [hk] at hv <;> omega
      have e1 : (delM i).Adj (L i) (L k) := delM_adj_LL.2 (Or.inr (by rw [hk] <;> omega))
      have e2 : (delM i).Adj (L k) (R k) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hki h⟩
      have e3 : (delM i).Adj (R k) (R b) := delM_adj_RR.2 ⟨hkb, hnadj⟩
      have e4 : (delM i).Adj (R b) (L b) := delM_adj_RL.2 ⟨rfl, by rintro ⟨h, _⟩; omega⟩
      exact edist_le_four e1 e2 e3 e4
  · rw [hbi] at ⊢
    rcases hfar with hfar | hfar
    · let k : Fin n := ⟨i.val + 1, by omega⟩
      have hk : (k:ℕ) = i.val + 1 := rfl
      have hka : k ≠ a := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
      have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
      have hnadj : ¬ AdjP a k := by
        intro hh; have hv : a.val + 1 = k.val ∨ k.val + 1 = a.val := hh
        rw [hk] at hv <;> omega
      have e1 : (delM i).Adj (L a) (R a) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; omega⟩
      have e2 : (delM i).Adj (R a) (R k) := delM_adj_RR.2 ⟨Ne.symm hka, hnadj⟩
      have e3 : (delM i).Adj (R k) (L k) := delM_adj_RL.2 ⟨rfl, by rintro ⟨h, _⟩; exact hki h⟩
      have e4 : (delM i).Adj (L k) (L i) := delM_adj_LL.2 (Or.inr (by rw [hk] <;> omega))
      exact edist_le_four e1 e2 e3 e4
    · let k : Fin n := ⟨i.val - 1, by omega⟩
      have hk : (k:ℕ) = i.val - 1 := rfl
      have hka : k ≠ a := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
      have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
      have hnadj : ¬ AdjP a k := by
        intro hh; have hv : a.val + 1 = k.val ∨ k.val + 1 = a.val := hh
        rw [hk] at hv <;> omega
      have e1 : (delM i).Adj (L a) (R a) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; omega⟩
      have e2 : (delM i).Adj (R a) (R k) := delM_adj_RR.2 ⟨Ne.symm hka, hnadj⟩
      have e3 : (delM i).Adj (R k) (L k) := delM_adj_RL.2 ⟨rfl, by rintro ⟨h, _⟩; exact hki h⟩
      have e4 : (delM i).Adj (L k) (L i) := delM_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
      exact edist_le_four e1 e2 e3 e4

lemma match_LL_point {i a b : Fin n} (hne : a ≠ b) :
    weight ((G n).edist (L a) (L b)) - deltaMatch i (L a) (L b) ≤
      weight ((delM i).edist (L a) (L b)) := by
  by_cases hch : (a = i ∧ (i.val + 4 ≤ b.val ∨ b.val + 4 ≤ i.val)) ∨
                (b = i ∧ (i.val + 4 ≤ a.val ∨ a.val + 4 ≤ i.val))
  · rw [deltaMatch, if_pos hch]
    have hd : (G n).edist (L a) (L b) = 3 := by
      rw [edist_LL, if_neg hne]
      have hnadj : ¬ AdjP a b := by
        rcases hch with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
        · unfold AdjP; omega
        · unfold AdjP; omega
      rw [if_neg hnadj]
      have hntwo : ¬ TwoP a b := by
        rcases hch with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
        · unfold TwoP; omega
        · unfold TwoP; omega
      rw [if_neg hntwo]
    have hw : (delM i).edist (L a) (L b) ≤ 4 := delM_LL_walk_four hch
    have hanti : (1/16 : ℚ) ≤ weight ((delM i).edist (L a) (L b)) := by
      have := weight_anti hw
      simpa [weight_four] using this
    rw [hd, weight_three]
    linarith
  · rw [deltaMatch, if_neg hch]
    have hle := delM_LL_le_old hch
    have hsub : (G n).edist (L a) (L b) ≤ (delM i).edist (L a) (L b) :=
      edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
    have heq : (delM i).edist (L a) (L b) = (G n).edist (L a) (L b) :=
      le_antisymm hle hsub
    rw [heq]
    simp only [sub_zero]
    exact le_rfl

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma deltaMatch_RL_eq {i a b : Fin n} :
    deltaMatch i (R a) (L b) = deltaMatch i (L b) (R a) := by
  simp only [deltaMatch]
  unfold AdjP
  split_ifs <;> simp_all [adjP_symm]

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
lemma match_LR_point (hn : 5 ≤ n) {i a b : Fin n} :
    weight ((G n).edist (L a) (R b)) - deltaMatch i (L a) (R b) ≤
      weight ((delM i).edist (L a) (R b)) := by
  have hlt_i : i.val < n := i.isLt
  have hlt_a : a.val < n := a.isLt
  have hlt_b : b.val < n := b.isLt
  rw [deltaMatch]
  by_cases h1 : a = i ∧ b = i
  · rw [if_pos h1]
    obtain ⟨hai, hbi⟩ := h1
    rw [hai, hbi]
    have hd : (G n).edist (L i) (R i) = 1 := by rw [edist_LR, if_pos rfl]
    have hw : (delM i).edist (L i) (R i) ≤ 4 := by
      by_cases hcase : i.val + 2 < n
      · let k1 : Fin n := ⟨i.val + 1, by omega⟩
        let k2 : Fin n := ⟨i.val + 2, by omega⟩
        have hk1 : (k1:ℕ) = i.val + 1 := rfl
        have hk2 : (k2:ℕ) = i.val + 2 := rfl
        have hk2i : k2 ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk2] at hv <;> omega
        have hnadj : ¬ AdjP k2 i := by
          intro hh; have hv : k2.val + 1 = i.val ∨ i.val + 1 = k2.val := hh
          rw [hk2] at hv <;> omega
        have e1 : (delM i).Adj (L i) (L k1) := delM_adj_LL.2 (Or.inl (by rw [hk1] <;> omega))
        have e2 : (delM i).Adj (L k1) (L k2) := delM_adj_LL.2 (Or.inl (by rw [hk1, hk2] <;> omega))
        have e3 : (delM i).Adj (L k2) (R k2) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hk2i h⟩
        have e4 : (delM i).Adj (R k2) (R i) := delM_adj_RR.2 ⟨hk2i, hnadj⟩
        exact edist_le_four e1 e2 e3 e4
      · let k1 : Fin n := ⟨i.val - 1, by omega⟩
        let k2 : Fin n := ⟨i.val - 2, by omega⟩
        have hk1 : (k1:ℕ) = i.val - 1 := rfl
        have hk2 : (k2:ℕ) = i.val - 2 := rfl
        have hk2i : k2 ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk2] at hv <;> omega
        have hnadj : ¬ AdjP k2 i := by
          intro hh; have hv : k2.val + 1 = i.val ∨ i.val + 1 = k2.val := hh
          rw [hk2] at hv <;> omega
        have e1 : (delM i).Adj (L i) (L k1) := delM_adj_LL.2 (Or.inr (by rw [hk1] <;> omega))
        have e2 : (delM i).Adj (L k1) (L k2) := delM_adj_LL.2 (Or.inr (by rw [hk1, hk2] <;> omega))
        have e3 : (delM i).Adj (L k2) (R k2) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hk2i h⟩
        have e4 : (delM i).Adj (R k2) (R i) := delM_adj_RR.2 ⟨hk2i, hnadj⟩
        exact edist_le_four e1 e2 e3 e4
    calc weight ((G n).edist (L i) (R i)) - 7/16 = weight 4 := by
          rw [hd, weight_one, weight_four]; norm_num
      _ ≤ weight ((delM i).edist (L i) (R i)) := weight_anti hw
  · rw [if_neg h1]
    by_cases h2 : a = i ∧ b ≠ i ∧ ¬ AdjP i b
    · rw [if_pos h2]
      obtain ⟨hai, hne, hnadj⟩ := h2
      rw [hai] at ⊢
      have hne' : b ≠ i := hne
      have hd : (G n).edist (L i) (R b) = 2 := by
        rw [edist_LR, if_neg (fun h => hne' h.symm)]
      have hw : (delM i).edist (L i) (R b) ≤ 3 := by
        have hcase : i.val + 2 ≤ b.val ∨ b.val + 2 ≤ i.val := by
          unfold AdjP at hnadj; omega
        rcases hcase with hcase | hcase
        · by_cases heq : b.val = i.val + 2
          · let k : Fin n := ⟨i.val + 1, by omega⟩
            have hk : (k:ℕ) = i.val + 1 := rfl
            have e1 : (delM i).Adj (L i) (L k) := delM_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
            have e2 : (delM i).Adj (L k) (L b) := delM_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
            have e3 : (delM i).Adj (L b) (R b) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hne' h⟩
            exact edist_le_three e1 e2 e3
          · have hb3 : i.val + 3 ≤ b.val := by omega
            let k : Fin n := ⟨i.val + 1, by omega⟩
            have hk : (k:ℕ) = i.val + 1 := rfl
            have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
            have hkb : k ≠ b := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
            have hnadj' : ¬ AdjP k b := by
              intro hh; have hv : k.val + 1 = b.val ∨ b.val + 1 = k.val := hh
              rw [hk] at hv <;> omega
            have e1 : (delM i).Adj (L i) (L k) := delM_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
            have e2 : (delM i).Adj (L k) (R k) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hki h⟩
            have e3 : (delM i).Adj (R k) (R b) := delM_adj_RR.2 ⟨hkb, hnadj'⟩
            exact edist_le_three e1 e2 e3
        · by_cases heq : b.val = i.val - 2
          · let k : Fin n := ⟨i.val - 1, by omega⟩
            have hk : (k:ℕ) = i.val - 1 := rfl
            have e1 : (delM i).Adj (L i) (L k) := delM_adj_LL.2 (Or.inr (by rw [hk] <;> omega))
            have e2 : (delM i).Adj (L k) (L b) := delM_adj_LL.2 (Or.inr (by rw [hk] <;> omega))
            have e3 : (delM i).Adj (L b) (R b) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hne' h⟩
            exact edist_le_three e1 e2 e3
          · have hb3 : b.val + 3 ≤ i.val := by omega
            let k : Fin n := ⟨i.val - 1, by omega⟩
            have hk : (k:ℕ) = i.val - 1 := rfl
            have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
            have hkb : k ≠ b := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
            have hnadj' : ¬ AdjP k b := by
              intro hh; have hv : k.val + 1 = b.val ∨ b.val + 1 = k.val := hh
              rw [hk] at hv <;> omega
            have e1 : (delM i).Adj (L i) (L k) := delM_adj_LL.2 (Or.inr (by rw [hk] <;> omega))
            have e2 : (delM i).Adj (L k) (R k) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hki h⟩
            have e3 : (delM i).Adj (R k) (R b) := delM_adj_RR.2 ⟨hkb, hnadj'⟩
            exact edist_le_three e1 e2 e3
      calc weight ((G n).edist (L i) (R b)) - 1/8 = weight 3 := by
            rw [hd, weight_two, weight_three]; norm_num
        _ ≤ weight ((delM i).edist (L i) (R b)) := weight_anti hw
    · rw [if_neg h2]
      by_cases h3 : b = i ∧ AdjP a i
      · rw [if_pos h3]
        obtain ⟨hbi, hadj⟩ := h3
        rw [hbi] at ⊢
        have hai : a ≠ i := by
          intro hh
          exact h1 ⟨hh, hbi⟩
        have hd : (G n).edist (L a) (R i) = 2 := by
          rw [edist_LR, if_neg (fun h => hai h)]
        have hw : (delM i).edist (L a) (R i) ≤ 3 := by
          unfold AdjP at hadj
          rcases hadj with hadj | hadj
          · -- a = i-1
            by_cases hcase : 2 ≤ i.val
            · let k : Fin n := ⟨i.val - 2, by omega⟩
              have hk : (k:ℕ) = i.val - 2 := rfl
              have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
              have hnadj : ¬ AdjP k i := by
                intro hh; have hv : k.val + 1 = i.val ∨ i.val + 1 = k.val := hh
                rw [hk] at hv <;> omega
              have e1 : (delM i).Adj (L a) (L k) := delM_adj_LL.2 (Or.inr (by rw [hk] <;> omega))
              have e2 : (delM i).Adj (L k) (R k) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hki h⟩
              have e3 : (delM i).Adj (R k) (R i) := delM_adj_RR.2 ⟨hki, hnadj⟩
              exact edist_le_three e1 e2 e3
            · have hi1 : i.val = 1 := by omega
              let k : Fin n := ⟨3, by omega⟩
              have hk : (k:ℕ) = 3 := rfl
              have hk0 : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
              have hnadj0 : ¬ AdjP a k := by
                intro hh; have hv : a.val + 1 = k.val ∨ k.val + 1 = a.val := hh
                rw [hk] at hv <;> omega
              have hnadjk : ¬ AdjP k i := by
                intro hh; have hv : k.val + 1 = i.val ∨ i.val + 1 = k.val := hh
                rw [hk] at hv <;> omega
              have e1 : (delM i).Adj (L a) (R a) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hai h⟩
              have e2 : (delM i).Adj (R a) (R k) := delM_adj_RR.2 ⟨by rintro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega, hnadj0⟩
              have e3 : (delM i).Adj (R k) (R i) := delM_adj_RR.2 ⟨hk0, hnadjk⟩
              exact edist_le_three e1 e2 e3
          · -- a = i+1
            by_cases hcase : i.val + 2 < n
            · let k : Fin n := ⟨i.val + 2, by omega⟩
              have hk : (k:ℕ) = i.val + 2 := rfl
              have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
              have hnadj : ¬ AdjP k i := by
                intro hh; have hv : k.val + 1 = i.val ∨ i.val + 1 = k.val := hh
                rw [hk] at hv <;> omega
              have e1 : (delM i).Adj (L a) (L k) := delM_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
              have e2 : (delM i).Adj (L k) (R k) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hki h⟩
              have e3 : (delM i).Adj (R k) (R i) := delM_adj_RR.2 ⟨hki, hnadj⟩
              exact edist_le_three e1 e2 e3
            · have hi2 : 2 ≤ i.val := by omega
              let k : Fin n := ⟨i.val - 2, by omega⟩
              have hk : (k:ℕ) = i.val - 2 := rfl
              have hki : k ≠ i := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
              have hka : k ≠ a := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv <;> omega
              have hnadj : ¬ AdjP a k := by
                intro hh; have hv : a.val + 1 = k.val ∨ k.val + 1 = a.val := hh
                rw [hk] at hv <;> omega
              have hnk : ¬ AdjP k i := by
                intro hh; have hv : k.val + 1 = i.val ∨ i.val + 1 = k.val := hh
                rw [hk] at hv <;> omega
              have e1 : (delM i).Adj (L a) (R a) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hai h⟩
              have e2 : (delM i).Adj (R a) (R k) := delM_adj_RR.2 ⟨Ne.symm hka, hnadj⟩
              have e3 : (delM i).Adj (R k) (R i) := delM_adj_RR.2 ⟨hki, hnk⟩
              exact edist_le_three e1 e2 e3
        calc weight ((G n).edist (L a) (R i)) - 1/8 = weight 3 := by
              rw [hd, weight_two, weight_three]; norm_num
          _ ≤ weight ((delM i).edist (L a) (R i)) := weight_anti hw
      · rw [if_neg h3]
        have hle : (delM i).edist (L a) (R b) ≤ (G n).edist (L a) (R b) := by
          rw [edist_LR]
          by_cases hab : a = b
          · rw [if_pos hab]
            have hai : a ≠ i := by rintro rfl; exact h1 ⟨rfl, hab.symm⟩
            exact le_of_eq (edist_eq_one_iff_adj.2 (delM_adj_LR.2 ⟨hab, by rintro ⟨h, _⟩; exact hai h⟩))
          · rw [if_neg hab]
            by_cases hai : a = i
            · have hbne : b ≠ i := by
                intro hh; exact hab (hai.trans hh.symm)
              have hp : AdjP i b := by
                by_contra hh
                exact h2 ⟨hai, hbne, hh⟩
              have hp' : AdjP a b := by rw [hai]; exact hp
              have h1 : (delM i).Adj (L a) (L b) := delM_adj_LL.2 hp'
              have h2 : (delM i).Adj (L b) (R b) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hbne h⟩
              exact edist_le_two h1 h2
            · by_cases hbi : b = i
              · have hnadj : ¬ AdjP a i := fun hh => h3 ⟨hbi, hh⟩
                rw [hbi] at ⊢
                have h1 : (delM i).Adj (L a) (R a) := delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hai h⟩
                have h2 : (delM i).Adj (R a) (R i) := delM_adj_RR.2 ⟨fun h => hai h, hnadj⟩
                exact edist_le_two h1 h2
              · by_cases habj : AdjP a b
                · exact edist_le_two (delM_adj_LL.2 habj)
                    (delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hbi h⟩)
                · exact edist_le_two (delM_adj_LR.2 ⟨rfl, by rintro ⟨h, _⟩; exact hai h⟩)
                    (delM_adj_RR.2 ⟨hab, habj⟩)
        have hsub : (G n).edist (L a) (R b) ≤ (delM i).edist (L a) (R b) :=
          edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
        have heq : (delM i).edist (L a) (R b) = (G n).edist (L a) (R b) := le_antisymm hle hsub
        rw [heq]
        simp only [sub_zero]
        exact le_rfl

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma match_RL_point (hn : 5 ≤ n) {i a b : Fin n} :
    weight ((G n).edist (R a) (L b)) - deltaMatch i (R a) (L b) ≤
      weight ((delM i).edist (R a) (L b)) := by
  rw [deltaMatch_RL_eq]
  have h1 : (G n).edist (R a) (L b) = (G n).edist (L b) (R a) := SimpleGraph.edist_comm
  have h2 : (delM i).edist (R a) (L b) = (delM i).edist (L b) (R a) := SimpleGraph.edist_comm
  rw [h1, h2]
  exact match_LR_point hn (i := i) (a := b) (b := a)

lemma match_RR_point (hn : 5 ≤ n) {i a b : Fin n} (hne : a ≠ b) :
    weight ((G n).edist (R a) (R b)) - deltaMatch i (R a) (R b) ≤
      weight ((delM i).edist (R a) (R b)) := by
  simp only [deltaMatch]
  have hle : (delM i).edist (R a) (R b) ≤ (G n).edist (R a) (R b) := by
    rw [edist_RR hn, if_neg hne]
    by_cases hadj : AdjP a b
    · rw [if_pos hadj]
      obtain ⟨k, hki, hkj, h1, h2⟩ := exists_third hn hadj
      have h1' : ¬ AdjP a k := not_adjP_symm (i := a) (j := k) h1
      have e1 : (delM i).Adj (R a) (R k) := delM_adj_RR.2 ⟨Ne.symm hki, h1'⟩
      have e2 : (delM i).Adj (R k) (R b) := delM_adj_RR.2 ⟨hkj, h2⟩
      exact edist_le_two e1 e2
    · rw [if_neg hadj]
      exact le_of_eq (edist_eq_one_iff_adj.2 (delM_adj_RR.2 ⟨hne, hadj⟩))
  have hsub : (G n).edist (R a) (R b) ≤ (delM i).edist (R a) (R b) :=
    edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
  have heq : (delM i).edist (R a) (R b) = (G n).edist (R a) (R b) :=
    le_antisymm hle hsub
  rw [heq]
  simp only [sub_zero]
  exact le_rfl

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

abbrev Far {n : ℕ} (i j : Fin n) : Prop := i.val + 4 ≤ j.val ∨ j.val + 4 ≤ i.val

def N4 {n : ℕ} (i : Fin n) : ℕ := (Finset.univ.filter fun j : Fin n => Far i j).card

def Fa {n : ℕ} (i : Fin n) : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => i.val + 4 ≤ j.val)
def Fb {n : ℕ} (i : Fin n) : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val + 4 ≤ i.val)

lemma card_far_eq {n : ℕ} (i : Fin n) : N4 i = (n - i.val - 4) + (i.val - 3) := by
  have hdisj : Disjoint (Fa i) (Fb i) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Fa, Fb, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  have hunion : (Finset.univ.filter fun j : Fin n => Far i j) = Fa i ∪ Fb i := by
    ext j
    simp only [Far, Fa, Fb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  have hS1 : (Fa i).card = n - i.val - 4 := by
    by_cases h : i.val + 4 < n
    · have heq : Fa i = Finset.Icc (⟨i.val + 4, h⟩ : Fin n) ⟨n - 1, by omega⟩ := by
        ext j
        simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
        constructor
        · intro hj; exact ⟨hj, by omega⟩
        · rintro ⟨h1, h2⟩; omega
      rw [heq, Fin.card_Icc]
      have hi := i.isLt
      simp
      omega
    · have heq : Fa i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjlt := j.isLt
        omega
      rw [heq]
      simp
      omega
  have hS2 : (Fb i).card = i.val - 3 := by
    by_cases h : 4 ≤ i.val
    · have heq : Fb i = Finset.Icc (⟨0, by omega⟩ : Fin n) ⟨i.val - 4, by omega⟩ := by
        ext j
        simp only [Fb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
        constructor
        · intro hj; omega
        · rintro ⟨h1, h2⟩; omega
      rw [heq, Fin.card_Icc]
      simp
      omega
    · have heq : Fb i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        simp only [Fb, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        omega
      rw [heq]
      simp
      omega
  rw [show N4 i = ((Fa i) ∪ (Fb i)).card from by unfold N4; rw [hunion],
    Finset.card_union_of_disjoint hdisj, hS1, hS2]

lemma card_far_le {n : ℕ} (hn : 5 ≤ n) (i : Fin n) : N4 i ≤ n - 4 := by
  rw [card_far_eq]; omega

lemma card_far_zero {n : ℕ} (hn : 5 ≤ n) : N4 (⟨0, by omega⟩ : Fin n) = n - 4 := by
  rw [card_far_eq]; simp

lemma far_self (i : Fin n) : ¬ Far i i := by
  unfold Far; omega

lemma not_adjP_self (i : Fin n) : ¬ AdjP i i := by
  unfold AdjP; omega

def EN (i : Fin n) : ℕ := ((Finset.univ.erase i).filter fun a => AdjP i a).card
def MN (i : Fin n) : ℕ := ((Finset.univ.erase i).filter fun a => ¬ AdjP i a).card

lemma card_EN_MN (i : Fin n) : EN i + MN i = n - 1 := by
  unfold EN MN
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i) (p := fun a => AdjP i a)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
  simpa using h

lemma card_adjP_symm (i : Fin n) : (Finset.univ.filter fun a => AdjP a i).card = EN i := by
  unfold EN
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [adjP_symm]
  constructor
  · intro h
    exact ⟨⟨fun hh => by rw [hh] at h; exact not_adjP_self i h, trivial⟩, h⟩
  · rintro ⟨⟨hne, _⟩, h⟩
    exact h

lemma sum_ite_const {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℚ) :
    ∑ x, (if p x then c else 0) = c * ((Finset.univ.filter p).card : ℚ) := by
  rw [← Finset.sum_boole (R := ℚ) p Finset.univ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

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

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
lemma sum_LL_deltaMatch (i : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, deltaMatch i (L a) (L b) = (N4 i : ℚ) / 8 := by
  have hpoint : ∀ a b : Fin n, deltaMatch i (L a) (L b) =
      (if a = i ∧ Far i b then (1/16 : ℚ) else 0) +
      (if b = i ∧ Far i a then (1/16 : ℚ) else 0) := by
    intro a b
    simp only [deltaMatch]
    by_cases h1 : a = i ∧ Far i b
    · by_cases h2 : b = i ∧ Far i a
      · exfalso
        obtain ⟨hai, hf⟩ := h1
        obtain ⟨hbi, _⟩ := h2
        rw [hbi] at hf
        exact far_self i hf
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]
        ring
    · by_cases h2 : b = i ∧ Far i a
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]
        ring
      · rw [if_neg (fun h => h.elim h1 h2), if_neg h1, if_neg h2]
        ring
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hpoint a b))]
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ a : Fin n, ∑ b : Fin n,
      (if a = i ∧ Far i b then (1/16 : ℚ) else 0)) = (1/16 : ℚ) * (N4 i : ℚ) := by
    have hrow : ∀ a : Fin n, (∑ b : Fin n,
        (if a = i ∧ Far i b then (1/16 : ℚ) else 0)) =
        if a = i then (1/16 : ℚ) * (N4 i : ℚ) else 0 := by
      intro a
      by_cases ha : a = i
      · rw [if_pos ha]
        have hh : (∑ b : Fin n, (if a = i ∧ Far i b then (1/16 : ℚ) else 0)) =
            ∑ b : Fin n, (if Far i b then (1/16 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : Far i b <;> simp [ha, hb]
        rw [hh]
        exact sum_ite_const (Far i) (1/16)
      · rw [if_neg ha]
        apply Finset.sum_eq_zero
        intro b _
        simp [ha]
    rw [Finset.sum_congr rfl (fun a _ => hrow a)]
    rw [Finset.sum_ite_eq']
    simp
  have h2 : (∑ a : Fin n, ∑ b : Fin n,
      (if b = i ∧ Far i a then (1/16 : ℚ) else 0)) = (1/16 : ℚ) * (N4 i : ℚ) := by
    have hrow : ∀ a : Fin n, (∑ b : Fin n,
        (if b = i ∧ Far i a then (1/16 : ℚ) else 0)) =
        if Far i a then (1/16 : ℚ) else 0 := by
      intro a
      by_cases hpa : Far i a
      · rw [if_pos hpa]
        have hh : (∑ b : Fin n, (if b = i ∧ Far i a then (1/16 : ℚ) else 0)) =
            ∑ b : Fin n, (if b = i then (1/16 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hbi : b = i <;> simp [hpa, hbi]
        rw [hh]
        rw [Finset.sum_ite_eq']
        simp
      · rw [if_neg hpa]
        apply Finset.sum_eq_zero
        intro b _
        simp [hpa]
    rw [Finset.sum_congr rfl (fun a _ => hrow a)]
    rw [sum_ite_const]
    rfl
  rw [h1, h2]
  ring

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
lemma sum_LR_deltaMatch (hn : 5 ≤ n) (i : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, deltaMatch i (L a) (R b) =
      7/16 + (n - 1 : ℚ) / 8 := by
  have hpoint : ∀ a b : Fin n, deltaMatch i (L a) (R b) =
      (if a = i ∧ b = i then (7/16 : ℚ) else 0) +
      (if a = i ∧ b ≠ i ∧ ¬ AdjP i b then (1/8 : ℚ) else 0) +
      (if b = i ∧ AdjP a i then (1/8 : ℚ) else 0) := by
    intro a b
    simp only [deltaMatch]
    by_cases h1 : a = i ∧ b = i
    · have h2 : ¬ (a = i ∧ b ≠ i ∧ ¬ AdjP i b) := by rintro ⟨-, hbne, -⟩; exact hbne h1.2
      have h3 : ¬ (b = i ∧ AdjP a i) := by
        rintro ⟨-, hadj⟩
        rw [h1.1] at hadj
        exact not_adjP_self i hadj
      simp [h1, h2, h3]
    · by_cases h2 : a = i ∧ b ≠ i ∧ ¬ AdjP i b
      · have h3 : ¬ (b = i ∧ AdjP a i) := by rintro ⟨hbi, -⟩; exact h2.2.1 hbi
        simp [h1, h2, h3]
      · by_cases h3 : b = i ∧ AdjP a i
        · have hai : ¬ a = i := by rintro rfl; exact h1 ⟨rfl, h3.1⟩
          simp [h1, h2, h3, hai]
        · simp [h1, h2, h3]

  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hpoint a b))]
  simp only [Finset.sum_add_distrib]
  have hT1 : (∑ a : Fin n, ∑ b : Fin n, (if a = i ∧ b = i then (7/16 : ℚ) else 0)) = 7/16 := by
    have hrow : ∀ a : Fin n, (∑ b : Fin n, (if a = i ∧ b = i then (7/16 : ℚ) else 0)) =
        if a = i then (7/16 : ℚ) else 0 := by
      intro a
      by_cases ha : a = i
      · rw [if_pos ha]
        have hh : (∑ b : Fin n, (if a = i ∧ b = i then (7/16 : ℚ) else 0)) =
            ∑ b : Fin n, (if b = i then (7/16 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : b = i <;> simp [ha, hb]
        rw [hh, Finset.sum_ite_eq']
        simp
      · rw [if_neg ha]
        apply Finset.sum_eq_zero
        intro b _
        simp [ha]
    rw [Finset.sum_congr rfl (fun a _ => hrow a)]
    rw [Finset.sum_ite_eq']
    simp
  have hT2 : (∑ a : Fin n, ∑ b : Fin n,
      (if a = i ∧ b ≠ i ∧ ¬ AdjP i b then (1/8 : ℚ) else 0)) =
      (1/8 : ℚ) * (MN i : ℚ) := by
    have hrow : ∀ a : Fin n, (∑ b : Fin n,
        (if a = i ∧ b ≠ i ∧ ¬ AdjP i b then (1/8 : ℚ) else 0)) =
        if a = i then (1/8 : ℚ) * (MN i : ℚ) else 0 := by
      intro a
      by_cases ha : a = i
      · rw [if_pos ha]
        have hset : (Finset.univ.filter fun b : Fin n => b ≠ i ∧ ¬ AdjP i b) =
            (Finset.univ.erase i).filter (fun b => ¬ AdjP i b) := by
          ext b; simp [Finset.mem_erase]
        have hh : (∑ b : Fin n, (if a = i ∧ b ≠ i ∧ ¬ AdjP i b then (1/8 : ℚ) else 0)) =
            ∑ b : Fin n, (if b ≠ i ∧ ¬ AdjP i b then (1/8 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : b ≠ i ∧ ¬ AdjP i b <;> simp [ha, hb]
        rw [hh, sum_ite_const, hset]
        rfl
      · rw [if_neg ha]
        apply Finset.sum_eq_zero
        intro b _
        simp [ha]
    rw [Finset.sum_congr rfl (fun a _ => hrow a)]
    rw [Finset.sum_ite_eq']
    simp
  have hT3 : (∑ a : Fin n, ∑ b : Fin n, (if b = i ∧ AdjP a i then (1/8 : ℚ) else 0)) =
      (1/8 : ℚ) * (EN i : ℚ) := by
    have hrow : ∀ a : Fin n, (∑ b : Fin n, (if b = i ∧ AdjP a i then (1/8 : ℚ) else 0)) =
        if AdjP a i then (1/8 : ℚ) else 0 := by
      intro a
      by_cases hpa : AdjP a i
      · rw [if_pos hpa]
        have hh : (∑ b : Fin n, (if b = i ∧ AdjP a i then (1/8 : ℚ) else 0)) =
            ∑ b : Fin n, (if b = i then (1/8 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : b = i <;> simp [hpa, hb]
        rw [hh, Finset.sum_ite_eq']
        simp
      · rw [if_neg hpa]
        apply Finset.sum_eq_zero
        intro b _
        simp [hpa]
    rw [Finset.sum_congr rfl (fun a _ => hrow a)]
    rw [sum_ite_const, card_adjP_symm]
  rw [hT1, hT2, hT3]
  have hc : (EN i : ℚ) + (MN i : ℚ) = (n : ℚ) - 1 := by
    have h := card_EN_MN i
    rw [← Nat.cast_add, h]
    exact Nat.cast_pred (by omega)
  nlinarith

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma sum_RL_deltaMatch (hn : 5 ≤ n) (i : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, deltaMatch i (R a) (L b) =
      7/16 + (n - 1 : ℚ) / 8 := by
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
    (fun b _ => deltaMatch_RL_eq (i := i) (a := a) (b := b)))]
  rw [Finset.sum_comm]
  exact sum_LR_deltaMatch hn i

lemma sum_RR_deltaMatch (i : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, deltaMatch i (R a) (R b) = 0 := by
  simp [deltaMatch]

set_option maxHeartbeats 1000000 in
lemma sum_deltaMatch_total (hn : 5 ≤ n) (i : Fin n) :
    ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, deltaMatch i u v =
      7/8 + (n - 1 : ℚ) / 4 + (N4 i : ℚ) / 8 := by
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [sum_LL_deltaMatch, sum_LR_deltaMatch hn, sum_RL_deltaMatch hn, sum_RR_deltaMatch]
  ring

lemma sum_deltaMatch_erase (i : Fin n) (u : Fin n ⊕ Fin n) :
    ∑ v ∈ Finset.univ.erase u, deltaMatch i u v = ∑ v, deltaMatch i u v := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n ⊕ Fin n))
    (fun v => deltaMatch i u v) (Finset.mem_univ u)
  rw [deltaMatch_self (i := i) u, add_zero] at h
  exact h

lemma sum_deltaMatch (hn : 5 ≤ n) (i : Fin n) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, deltaMatch i u v =
      7/8 + (n - 1 : ℚ) / 4 + (N4 i : ℚ) / 8 := by
  rw [show (∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, deltaMatch i u v) =
      ∑ u : Fin n ⊕ Fin n, ∑ v, deltaMatch i u v by
    apply Finset.sum_congr rfl
    intro u _
    exact sum_deltaMatch_erase i u]
  exact sum_deltaMatch_total hn i

lemma sum_deltaMatch_le (hn : 5 ≤ n) (i : Fin n) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, deltaMatch i u v ≤
      (3 * (n : ℚ) + 1) / 8 := by
  rw [sum_deltaMatch hn i]
  have hN : (N4 i : ℚ) ≤ (n - 4 : ℕ) := by exact_mod_cast card_far_le hn i
  have hnq : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := Nat.cast_sub (by omega : 4 ≤ n)
  rw [hnq] at hN
  nlinarith

lemma sum_deltaMatch_zero (hn : 5 ≤ n) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
        deltaMatch (⟨0, by omega⟩ : Fin n) u v = (3 * (n : ℚ) + 1) / 8 := by
  rw [sum_deltaMatch hn (⟨0, by omega⟩ : Fin n)]
  have hN : N4 (⟨0, by omega⟩ : Fin n) = n - 4 := card_far_zero hn
  rw [hN]
  have hnq : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := Nat.cast_sub (by omega : 4 ≤ n)
  rw [hnq]
  ring

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

abbrev delL (a b : Fin n) : SimpleGraph (Fin n ⊕ Fin n) := (G n).deleteEdges {s(L a, L b)}

lemma delL_adj_LL {a b x y : Fin n} :
    (delL a b).Adj (L x) (L y) ↔ AdjP x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
  rw [delL, delete_adj, adj_LL]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; exact hne (by simp)
    · rintro ⟨rfl, rfl⟩; exact hne (by simp [Sym2.eq_swap])
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, ?_⟩
    intro he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h1 ⟨Sum.inl.inj hx, Sum.inl.inj hy⟩
    · exact h2 ⟨Sum.inl.inj hx, Sum.inl.inj hy⟩

lemma delL_adj_LR {a b x y : Fin n} : (delL a b).Adj (L x) (R y) ↔ x = y := by
  rw [delL, delete_adj, adj_LR]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by simp [Sym2.eq_iff]⟩

lemma delL_adj_RL {a b x y : Fin n} : (delL a b).Adj (R x) (L y) ↔ x = y := by
  rw [delL, delete_adj, adj_RL]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by simp [Sym2.eq_iff]⟩

lemma delL_adj_RR {a b x y : Fin n} : (delL a b).Adj (R x) (R y) ↔ x ≠ y ∧ ¬ AdjP x y := by
  rw [delL, delete_adj, adj_RR]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by simp [Sym2.eq_iff]⟩

/-- `a-1` (junk value `a` at `0`). -/
def prevFin (a : Fin n) : Fin n := if h : a.val = 0 then a else ⟨a.val - 1, by omega⟩

/-- `b+1` (junk value `b` at the end). -/
def nextFin (b : Fin n) : Fin n := if h : b.val + 1 < n then ⟨b.val + 1, h⟩ else b

lemma prevFin_val {a : Fin n} (h : a.val ≠ 0) : (prevFin a).val = a.val - 1 := by
  unfold prevFin
  rw [dif_neg h]

lemma nextFin_val {b : Fin n} (h : b.val + 1 < n) : (nextFin b).val = b.val + 1 := by
  unfold nextFin
  rw [dif_pos h]

/-- Charge for deleting the path edge `L a -- L b` (with `b = a+1`). -/
def deltaLeft (a b : Fin n) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ
  | Sum.inl x, Sum.inl y =>
      if x = a ∧ y = b then 7/16
      else if x = b ∧ y = a then 7/16
      else if a.val ≠ 0 ∧ x = prevFin a ∧ y = b then 1/8
      else if a.val ≠ 0 ∧ x = b ∧ y = prevFin a then 1/8
      else if b.val + 1 < n ∧ x = a ∧ y = nextFin b then 1/8
      else if b.val + 1 < n ∧ x = nextFin b ∧ y = a then 1/8
      else 0
  | Sum.inl x, Sum.inr y =>
      if x = a ∧ y = b then 1/8 else if x = b ∧ y = a then 1/8 else 0
  | Sum.inr x, Sum.inl y =>
      if x = b ∧ y = a then 1/8 else if x = a ∧ y = b then 1/8 else 0
  | Sum.inr _, Sum.inr _ => 0

lemma deltaLeft_self {a b : Fin n} (hab : a ≠ b) (hab1 : a.val + 1 = b.val)
    (u : Fin n ⊕ Fin n) : deltaLeft a b u u = 0 := by
  have hprev : prevFin a ≠ b := by
    intro hh
    have hv := congrArg Fin.val hh
    by_cases ha : a.val = 0
    · rw [prevFin, dif_pos ha] at hv
      omega
    · rw [prevFin_val ha] at hv
      omega
  have hnext : nextFin b ≠ a := by
    intro hh
    have hv := congrArg Fin.val hh
    by_cases hb : b.val + 1 < n
    · rw [nextFin_val hb] at hv
      omega
    · rw [nextFin, dif_neg hb] at hv
      omega
  have hprev' : b ≠ prevFin a := fun h => hprev h.symm
  have hnext' : a ≠ nextFin b := fun h => hnext h.symm
  rcases u with x | x
  · simp only [deltaLeft]
    by_cases h1 : x = a
    · by_cases h2 : x = b
      · exact absurd (h1.symm.trans h2) hab
      · simp [h1, h2, hab, hab.symm, hprev, hprev', hnext, hnext']
    · by_cases h2 : x = b
      · simp [h1, h2, hab, hab.symm, hprev, hprev', hnext, hnext']
      · simp [h1, h2, hab, hab.symm, hprev, hprev', hnext, hnext']
  · simp [deltaLeft]

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma delL_walk4_deleted (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val) :
    (delL a b).edist (L a) (L b) ≤ 4 := by
  by_cases ha0 : a.val = 0
  · have hb1 : b.val = 1 := by omega
    let k : Fin n := ⟨2, by omega⟩
    have hk : (k:ℕ) = 2 := rfl
    have e1 : (delL a b).Adj (L a) (R a) := delL_adj_LR.2 rfl
    have e2 : (delL a b).Adj (R a) (R k) := by
      rw [delL_adj_RR]
      refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv; omega, ?_⟩
      unfold AdjP; rw [show (a:ℕ)=0 from ha0, hk]; omega
    have e3 : (delL a b).Adj (R k) (L k) := delL_adj_RL.2 rfl
    have e4 : (delL a b).Adj (L k) (L b) := by
      rw [delL_adj_LL]
      refine ⟨?_, ?_, ?_⟩
      · unfold AdjP; rw [hk, hb1]; omega
      · rintro ⟨h1, h2⟩; have hv := congrArg Fin.val h1; rw [hk] at hv; omega
      · rintro ⟨h1, h2⟩; have hv := congrArg Fin.val h1; rw [hk] at hv; omega
    exact edist_le_four e1 e2 e3 e4
  · have hapos : 0 < a.val := by omega
    let c : Fin n := ⟨a.val - 1, by omega⟩
    have hc : (c:ℕ) = a.val - 1 := rfl
    have e1 : (delL a b).Adj (L a) (L c) := by
      rw [delL_adj_LL]
      refine ⟨?_, ?_, ?_⟩
      · unfold AdjP; rw [hc]; omega
      · rintro ⟨-, hy⟩
        exact (by simp only [hc]; omega : (c:ℕ) ≠ b.val) (congrArg Fin.val hy)
      · rintro ⟨hx, -⟩
        exact (by omega : a.val ≠ b.val) (congrArg Fin.val hx)
    have e2 : (delL a b).Adj (L c) (R c) := delL_adj_LR.2 rfl
    have e3 : (delL a b).Adj (R c) (R b) := by
      rw [delL_adj_RR]
      refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hc] at hv; omega, ?_⟩
      unfold AdjP; rw [hc]; omega
    have e4 : (delL a b).Adj (R b) (L b) := delL_adj_RL.2 rfl
    exact edist_le_four e1 e2 e3 e4

lemma delL_walk3_prev (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val) (ha0 : a.val ≠ 0) :
    (delL a b).edist (L (prevFin a)) (L b) ≤ 3 := by
  have hp : (prevFin a).val = a.val - 1 := prevFin_val ha0
  have e1 : (delL a b).Adj (L (prevFin a)) (R (prevFin a)) := delL_adj_LR.2 rfl
  have e2 : (delL a b).Adj (R (prevFin a)) (R b) := by
    rw [delL_adj_RR]
    refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hp] at hv; omega, ?_⟩
    unfold AdjP; rw [hp]; omega
  have e3 : (delL a b).Adj (R b) (L b) := delL_adj_RL.2 rfl
  exact edist_le_three e1 e2 e3

lemma delL_walk3_next (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val)
    (hb : b.val + 1 < n) :
    (delL a b).edist (L a) (L (nextFin b)) ≤ 3 := by
  have hnxt : (nextFin b).val = b.val + 1 := nextFin_val hb
  have e1 : (delL a b).Adj (L a) (R a) := delL_adj_LR.2 rfl
  have e2 : (delL a b).Adj (R a) (R (nextFin b)) := by
    rw [delL_adj_RR]
    refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hnxt] at hv; omega, ?_⟩
    unfold AdjP; rw [hnxt]; omega
  have e3 : (delL a b).Adj (R (nextFin b)) (L (nextFin b)) := delL_adj_RL.2 rfl
  exact edist_le_three e1 e2 e3

lemma delL_walk3_LR_ab (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val) :
    (delL a b).edist (L a) (R b) ≤ 3 := by
  by_cases ha0 : a.val = 0
  · let k : Fin n := ⟨3, by omega⟩
    have hk : (k:ℕ) = 3 := rfl
    have hb1 : b.val = 1 := by omega
    have e1 : (delL a b).Adj (L a) (R a) := delL_adj_LR.2 rfl
    have e2 : (delL a b).Adj (R a) (R k) := by
      rw [delL_adj_RR]
      refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv; omega, ?_⟩
      unfold AdjP; rw [hk]; omega
    have e3 : (delL a b).Adj (R k) (R b) := by
      rw [delL_adj_RR]
      refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv; omega, ?_⟩
      unfold AdjP; rw [hk]; omega
    exact edist_le_three e1 e2 e3
  · have hp : (prevFin a).val = a.val - 1 := prevFin_val ha0
    have e1 : (delL a b).Adj (L a) (L (prevFin a)) := by
      rw [delL_adj_LL]
      refine ⟨?_, ?_, ?_⟩
      · unfold AdjP; rw [hp]; omega
      · rintro ⟨-, hy⟩
        exact (by simp only [hp]; omega : (prevFin a).val ≠ b.val) (congrArg Fin.val hy)
      · rintro ⟨hx, -⟩
        exact (by omega : a.val ≠ b.val) (congrArg Fin.val hx)
    have e2 : (delL a b).Adj (L (prevFin a)) (R (prevFin a)) := delL_adj_LR.2 rfl
    have e3 : (delL a b).Adj (R (prevFin a)) (R b) := by
      rw [delL_adj_RR]
      refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hp] at hv; omega, ?_⟩
      unfold AdjP; rw [hp]; omega
    exact edist_le_three e1 e2 e3

lemma delL_walk3_LR_rev (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val) :
    (delL a b).edist (R b) (L a) ≤ 3 := by
  rw [SimpleGraph.edist_comm]
  exact delL_walk3_LR_ab hn hab1

lemma delL_walk3_LR_ba (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val) :
    (delL a b).edist (L b) (R a) ≤ 3 := by
  by_cases hb : b.val + 1 < n
  · have hnxt : (nextFin b).val = b.val + 1 := nextFin_val hb
    have e1 : (delL a b).Adj (L b) (L (nextFin b)) := by
      rw [delL_adj_LL]
      refine ⟨?_, ?_, ?_⟩
      · unfold AdjP; rw [hnxt]; omega
      · rintro ⟨hx, -⟩
        exact (by omega : b.val ≠ a.val) (congrArg Fin.val hx)
      · rintro ⟨-, hy⟩
        exact (by simp only [hnxt]; omega : (nextFin b).val ≠ a.val) (congrArg Fin.val hy)
    have e2 : (delL a b).Adj (L (nextFin b)) (R (nextFin b)) := delL_adj_LR.2 rfl
    have e3 : (delL a b).Adj (R (nextFin b)) (R a) := by
      rw [delL_adj_RR]
      refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hnxt] at hv; omega, ?_⟩
      unfold AdjP; rw [hnxt]; omega
    exact edist_le_three e1 e2 e3
  · have hbend : b.val = n - 1 := by omega
    have han : 3 ≤ a.val := by omega
    let k : Fin n := ⟨a.val - 2, by omega⟩
    have hk : (k:ℕ) = a.val - 2 := rfl
    have e1 : (delL a b).Adj (L b) (R b) := delL_adj_LR.2 rfl
    have e2 : (delL a b).Adj (R b) (R k) := by
      rw [delL_adj_RR]
      refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv; omega, ?_⟩
      unfold AdjP; rw [hk]; omega
    have e3 : (delL a b).Adj (R k) (R a) := by
      rw [delL_adj_RR]
      refine ⟨by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv; omega, ?_⟩
      unfold AdjP; rw [hk]; omega
    exact edist_le_three e1 e2 e3

lemma delL_walk3_RL_rev (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val) :
    (delL a b).edist (R a) (L b) ≤ 3 := by
  rw [SimpleGraph.edist_comm]
  exact delL_walk3_LR_ba hn hab1

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma sum_deltaLeft (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, deltaLeft a b u v ≤ (15/8 : ℚ) := by
  have hab_ne : a ≠ b := by intro h; have hv := congrArg Fin.val h; omega
  have hprev : prevFin a ≠ b := by
    intro hh; have hv := congrArg Fin.val hh
    by_cases ha : a.val = 0
    · rw [prevFin, dif_pos ha] at hv; omega
    · rw [prevFin_val ha] at hv; omega
  have hnext : nextFin b ≠ a := by
    intro hh; have hv := congrArg Fin.val hh
    by_cases hb : b.val + 1 < n
    · rw [nextFin_val hb] at hv; omega
    · rw [nextFin, dif_neg hb] at hv; omega
  let T1 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L a ∧ v = L b then 7/16 else 0
  let T2 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L b ∧ v = L a then 7/16 else 0
  let T3 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L (prevFin a) ∧ v = L b then 1/8 else 0
  let T4 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L b ∧ v = L (prevFin a) then 1/8 else 0
  let T5 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L a ∧ v = L (nextFin b) then 1/8 else 0
  let T6 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L (nextFin b) ∧ v = L a then 1/8 else 0
  let T7 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L a ∧ v = R b then 1/8 else 0
  let T8 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L b ∧ v = R a then 1/8 else 0
  let T9 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = R b ∧ v = L a then 1/8 else 0
  let T10 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = R a ∧ v = L b then 1/8 else 0
  have hT1n : ∀ u v, 0 ≤ T1 u v := by intro u v; unfold T1; split_ifs <;> norm_num
  have hT2n : ∀ u v, 0 ≤ T2 u v := by intro u v; unfold T2; split_ifs <;> norm_num
  have hT3n : ∀ u v, 0 ≤ T3 u v := by intro u v; unfold T3; split_ifs <;> norm_num
  have hT4n : ∀ u v, 0 ≤ T4 u v := by intro u v; unfold T4; split_ifs <;> norm_num
  have hT5n : ∀ u v, 0 ≤ T5 u v := by intro u v; unfold T5; split_ifs <;> norm_num
  have hT6n : ∀ u v, 0 ≤ T6 u v := by intro u v; unfold T6; split_ifs <;> norm_num
  have hT7n : ∀ u v, 0 ≤ T7 u v := by intro u v; unfold T7; split_ifs <;> norm_num
  have hT8n : ∀ u v, 0 ≤ T8 u v := by intro u v; unfold T8; split_ifs <;> norm_num
  have hT9n : ∀ u v, 0 ≤ T9 u v := by intro u v; unfold T9; split_ifs <;> norm_num
  have hT10n : ∀ u v, 0 ≤ T10 u v := by intro u v; unfold T10; split_ifs <;> norm_num
  have hle : ∀ u v, deltaLeft a b u v ≤
      T1 u v + T2 u v + T3 u v + T4 u v + T5 u v + T6 u v + T7 u v + T8 u v +
      T9 u v + T10 u v := by
    intro u v
    rcases u with x | x <;> rcases v with y | y
    · by_cases c1 : x = a ∧ y = b
      · have hd : deltaLeft a b (L x) (L y) = 7/16 := by simp [deltaLeft, c1]
        have ht : T1 (L x) (L y) = 7/16 := by simp [T1, c1]
        rw [hd, ht]
        linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT3n (L x) (L y), hT4n (L x) (L y),
          hT5n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y),
          hT9n (L x) (L y), hT10n (L x) (L y)]
      · by_cases c2 : x = b ∧ y = a
        · have hd : deltaLeft a b (L x) (L y) = 7/16 := by simp [deltaLeft, c1, c2]
          have ht : T2 (L x) (L y) = 7/16 := by simp [T2, c2]
          rw [hd, ht]
          linarith [hT1n (L x) (L y), hT3n (L x) (L y), hT4n (L x) (L y),
            hT5n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y),
            hT9n (L x) (L y), hT10n (L x) (L y)]
        · by_cases c3 : a.val ≠ 0 ∧ x = prevFin a ∧ y = b
          · have hpa : prevFin a ≠ a := by
              intro hh; have hv := congrArg Fin.val hh; rw [prevFin_val c3.1] at hv; omega
            have hd : deltaLeft a b (L x) (L y) = 1/8 := by
              simp [deltaLeft, c1, c2, c3, hpa, hprev, hab_ne]
            have ht : T3 (L x) (L y) = 1/8 := by simp [T3, c3.2]
            rw [hd, ht]
            linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT4n (L x) (L y),
              hT5n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y),
              hT9n (L x) (L y), hT10n (L x) (L y)]
          · by_cases c4 : a.val ≠ 0 ∧ x = b ∧ y = prevFin a
            · have hpa : prevFin a ≠ a := by
                intro hh; have hv := congrArg Fin.val hh; rw [prevFin_val c4.1] at hv; omega
              have hd : deltaLeft a b (L x) (L y) = 1/8 := by
                simp [deltaLeft, c1, c2, c3, c4, hpa, hprev, hab_ne]
              have ht : T4 (L x) (L y) = 1/8 := by simp [T4, c4.2]
              rw [hd, ht]
              linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT3n (L x) (L y),
                hT5n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y),
                hT9n (L x) (L y), hT10n (L x) (L y)]
            · by_cases c5 : b.val + 1 < n ∧ x = a ∧ y = nextFin b
              · have hpb : nextFin b ≠ b := by
                  intro hh; have hv := congrArg Fin.val hh; rw [nextFin_val c5.1] at hv; omega
                have hd : deltaLeft a b (L x) (L y) = 1/8 := by
                  simp [deltaLeft, c1, c2, c3, c4, c5, hpb, hnext, hab_ne]
                have ht : T5 (L x) (L y) = 1/8 := by simp [T5, c5.2]
                rw [hd, ht]
                linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT3n (L x) (L y),
                  hT4n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y),
                  hT9n (L x) (L y), hT10n (L x) (L y)]
              · by_cases c6 : b.val + 1 < n ∧ x = nextFin b ∧ y = a
                · have hpb : nextFin b ≠ b := by
                    intro hh; have hv := congrArg Fin.val hh; rw [nextFin_val c6.1] at hv; omega
                  have hd : deltaLeft a b (L x) (L y) = 1/8 := by
                    simp [deltaLeft, c1, c2, c3, c4, c5, c6, hpb, hnext, hab_ne]
                  have ht : T6 (L x) (L y) = 1/8 := by simp [T6, c6.2]
                  rw [hd, ht]
                  linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT3n (L x) (L y),
                    hT4n (L x) (L y), hT5n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y),
                    hT9n (L x) (L y), hT10n (L x) (L y)]
                · have hd : deltaLeft a b (L x) (L y) = 0 := by
                    simp [deltaLeft, c1, c2, c3, c4, c5, c6]
                  rw [hd]
                  linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT3n (L x) (L y),
                    hT4n (L x) (L y), hT5n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y),
                    hT8n (L x) (L y), hT9n (L x) (L y), hT10n (L x) (L y)]
    · by_cases c1 : x = a ∧ y = b
      · have hd : deltaLeft a b (L x) (R y) = 1/8 := by simp [deltaLeft, c1]
        have ht : T7 (L x) (R y) = 1/8 := by simp [T7, c1]
        rw [hd, ht]
        linarith [hT1n (L x) (R y), hT2n (L x) (R y), hT3n (L x) (R y), hT4n (L x) (R y),
          hT5n (L x) (R y), hT6n (L x) (R y), hT8n (L x) (R y), hT9n (L x) (R y),
          hT10n (L x) (R y)]
      · by_cases c2 : x = b ∧ y = a
        · have hd : deltaLeft a b (L x) (R y) = 1/8 := by simp [deltaLeft, c1, c2]
          have ht : T8 (L x) (R y) = 1/8 := by simp [T8, c2]
          rw [hd, ht]
          linarith [hT1n (L x) (R y), hT2n (L x) (R y), hT3n (L x) (R y), hT4n (L x) (R y),
            hT5n (L x) (R y), hT6n (L x) (R y), hT7n (L x) (R y), hT9n (L x) (R y),
            hT10n (L x) (R y)]
        · have hd : deltaLeft a b (L x) (R y) = 0 := by simp [deltaLeft, c1, c2]
          rw [hd]
          linarith [hT1n (L x) (R y), hT2n (L x) (R y), hT3n (L x) (R y), hT4n (L x) (R y),
            hT5n (L x) (R y), hT6n (L x) (R y), hT7n (L x) (R y), hT8n (L x) (R y),
            hT9n (L x) (R y), hT10n (L x) (R y)]
    · by_cases c1 : x = b ∧ y = a
      · have hd : deltaLeft a b (R x) (L y) = 1/8 := by simp [deltaLeft, c1]
        have ht : T9 (R x) (L y) = 1/8 := by simp [T9, c1]
        rw [hd, ht]
        linarith [hT1n (R x) (L y), hT2n (R x) (L y), hT3n (R x) (L y), hT4n (R x) (L y),
          hT5n (R x) (L y), hT6n (R x) (L y), hT7n (R x) (L y), hT8n (R x) (L y),
          hT10n (R x) (L y)]
      · by_cases c2 : x = a ∧ y = b
        · have hd : deltaLeft a b (R x) (L y) = 1/8 := by simp [deltaLeft, c1, c2]
          have ht : T10 (R x) (L y) = 1/8 := by simp [T10, c2]
          rw [hd, ht]
          linarith [hT1n (R x) (L y), hT2n (R x) (L y), hT3n (R x) (L y), hT4n (R x) (L y),
            hT5n (R x) (L y), hT6n (R x) (L y), hT7n (R x) (L y), hT8n (R x) (L y),
            hT9n (R x) (L y)]
        · have hd : deltaLeft a b (R x) (L y) = 0 := by simp [deltaLeft, c1, c2]
          rw [hd]
          linarith [hT1n (R x) (L y), hT2n (R x) (L y), hT3n (R x) (L y), hT4n (R x) (L y),
            hT5n (R x) (L y), hT6n (R x) (L y), hT7n (R x) (L y), hT8n (R x) (L y),
            hT9n (R x) (L y), hT10n (R x) (L y)]
    · rw [show deltaLeft a b (R x) (R y) = 0 from by simp [deltaLeft]]
      linarith [hT1n (R x) (R y), hT2n (R x) (R y), hT3n (R x) (R y), hT4n (R x) (R y),
        hT5n (R x) (R y), hT6n (R x) (R y), hT7n (R x) (R y), hT8n (R x) (R y),
        hT9n (R x) (R y), hT10n (R x) (R y)]
  calc ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, deltaLeft a b u v
      ≤ ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
          (T1 u v + T2 u v + T3 u v + T4 u v + T5 u v + T6 u v + T7 u v + T8 u v +
           T9 u v + T10 u v) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v _
        exact hle u v
    _ = 15/8 := by
        simp only [Finset.sum_add_distrib]
        have hT1 : (∑ u, ∑ v ∈ Finset.univ.erase u, T1 u v) = 7/16 :=
          sum_delta_pair (L a) (L b) (ne_L hab_ne) (7/16)
        have hT2 : (∑ u, ∑ v ∈ Finset.univ.erase u, T2 u v) = 7/16 :=
          sum_delta_pair (L b) (L a) (ne_L (Ne.symm hab_ne)) (7/16)
        have hT3 : (∑ u, ∑ v ∈ Finset.univ.erase u, T3 u v) = 1/8 :=
          sum_delta_pair (L (prevFin a)) (L b) (ne_L hprev) (1/8)
        have hT4 : (∑ u, ∑ v ∈ Finset.univ.erase u, T4 u v) = 1/8 :=
          sum_delta_pair (L b) (L (prevFin a)) (ne_L (Ne.symm hprev)) (1/8)
        have hT5 : (∑ u, ∑ v ∈ Finset.univ.erase u, T5 u v) = 1/8 :=
          sum_delta_pair (L a) (L (nextFin b)) (ne_L (Ne.symm hnext)) (1/8)
        have hT6 : (∑ u, ∑ v ∈ Finset.univ.erase u, T6 u v) = 1/8 :=
          sum_delta_pair (L (nextFin b)) (L a) (ne_L hnext) (1/8)
        have hT7 : (∑ u, ∑ v ∈ Finset.univ.erase u, T7 u v) = 1/8 :=
          sum_delta_pair (L a) (R b) (by simp) (1/8)
        have hT8 : (∑ u, ∑ v ∈ Finset.univ.erase u, T8 u v) = 1/8 :=
          sum_delta_pair (L b) (R a) (by simp) (1/8)
        have hT9 : (∑ u, ∑ v ∈ Finset.univ.erase u, T9 u v) = 1/8 :=
          sum_delta_pair (R b) (L a) (by simp) (1/8)
        have hT10 : (∑ u, ∑ v ∈ Finset.univ.erase u, T10 u v) = 1/8 :=
          sum_delta_pair (R a) (L b) (by simp) (1/8)
        rw [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10]
        norm_num

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma delL_LR_le_old {a b x y : Fin n}
    (h1 : ¬ (x = a ∧ y = b)) (h2 : ¬ (x = b ∧ y = a)) :
    (delL a b).edist (L x) (R y) ≤ (G n).edist (L x) (R y) := by
  rw [edist_LR]
  by_cases hxy : x = y
  · rw [if_pos hxy]
    exact le_of_eq (edist_eq_one_iff_adj.2 (delL_adj_LR.2 hxy))
  · rw [if_neg hxy]
    by_cases hadj : AdjP x y
    · exact edist_le_two (delL_adj_LL.2 ⟨hadj, h1, h2⟩) (delL_adj_LR.2 rfl)
    · exact edist_le_two (delL_adj_LR.2 rfl) (delL_adj_RR.2 ⟨hxy, hadj⟩)

lemma delL_RL_le_old {a b x y : Fin n}
    (h1 : ¬ (x = a ∧ y = b)) (h2 : ¬ (x = b ∧ y = a)) :
    (delL a b).edist (R x) (L y) ≤ (G n).edist (R x) (L y) := by
  have h1c : (delL a b).edist (R x) (L y) = (delL a b).edist (L y) (R x) :=
    SimpleGraph.edist_comm
  have h2c : (G n).edist (R x) (L y) = (G n).edist (L y) (R x) :=
    SimpleGraph.edist_comm
  rw [h1c, h2c]
  exact delL_LR_le_old (a := a) (b := b) (x := y) (y := x)
    (by rintro ⟨hy, hx⟩; exact h2 ⟨hx, hy⟩)
    (by rintro ⟨hy, hx⟩; exact h1 ⟨hx, hy⟩)

lemma delL_RR_le_old (hn : 5 ≤ n) {a b x y : Fin n} (hxy : x ≠ y) :
    (delL a b).edist (R x) (R y) ≤ (G n).edist (R x) (R y) := by
  rw [edist_RR hn, if_neg hxy]
  by_cases hadj : AdjP x y
  · rw [if_pos hadj]
    obtain ⟨k, hkx, hky, h1, h2⟩ := exists_third hn hadj
    have h1' : ¬ AdjP x k := not_adjP_symm (i := x) (j := k) h1
    exact edist_le_two (delL_adj_RR.2 ⟨Ne.symm hkx, h1'⟩)
      (delL_adj_RR.2 ⟨hky, h2⟩)
  · rw [if_neg hadj]
    exact le_of_eq (edist_eq_one_iff_adj.2 (delL_adj_RR.2 ⟨hxy, hadj⟩))

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
lemma delL_LL_le_old {a b x y : Fin n} (hab1 : a.val + 1 = b.val)
    (hdel1 : ¬ (x = a ∧ y = b)) (hdel2 : ¬ (x = b ∧ y = a))
    (hprev1 : ¬ (a.val ≠ 0 ∧ x = prevFin a ∧ y = b))
    (hprev2 : ¬ (a.val ≠ 0 ∧ x = b ∧ y = prevFin a))
    (hnext1 : ¬ (b.val + 1 < n ∧ x = a ∧ y = nextFin b))
    (hnext2 : ¬ (b.val + 1 < n ∧ x = nextFin b ∧ y = a))
    (hxy : x ≠ y) :
    (delL a b).edist (L x) (L y) ≤ (G n).edist (L x) (L y) := by
  rw [edist_LL, if_neg hxy]
  by_cases hadj : AdjP x y
  · rw [if_pos hadj]
    exact le_of_eq (edist_eq_one_iff_adj.2 (delL_adj_LL.2 ⟨hadj, hdel1, hdel2⟩))
  · rw [if_neg hadj]
    by_cases htwo : TwoP x y
    · rw [if_pos htwo]
      rcases htwo with h | h
      · -- x+2=y
        let k : Fin n := ⟨x.val + 1, by omega⟩
        have hk : (k:ℕ) = x.val + 1 := rfl
        have h1 : AdjP x k := Or.inl (by rw [hk] <;> omega)
        have h2 : AdjP k y := Or.inl (by rw [hk] <;> omega)
        have e1 : (delL a b).Adj (L x) (L k) := by
          refine delL_adj_LL.2 ⟨h1, ?_, ?_⟩
          · rintro ⟨hx, hkb⟩
            have hkbv := congrArg Fin.val hkb
            have hyv : y.val = b.val + 1 := by omega
            have hb : b.val + 1 < n := by omega
            have hynext : y = nextFin b := by ext; rw [nextFin_val hb]; omega
            exact hnext1 ⟨hb, hx, hynext⟩
          · rintro ⟨hxb, hka⟩
            have hkav := congrArg Fin.val hka
            omega
        have e2 : (delL a b).Adj (L k) (L y) := by
          refine delL_adj_LL.2 ⟨h2, ?_, ?_⟩
          · rintro ⟨hka, hyb⟩
            have hkav := congrArg Fin.val hka
            have ha0 : a.val ≠ 0 := by omega
            have hxprev : x = prevFin a := by ext; rw [prevFin_val ha0]; omega
            exact hprev1 ⟨ha0, hxprev, hyb⟩
          · rintro ⟨hkb, hya⟩
            have hkbv := congrArg Fin.val hkb
            omega
        exact edist_le_two e1 e2
      · -- y+2=x
        let k : Fin n := ⟨y.val + 1, by omega⟩
        have hk : (k:ℕ) = y.val + 1 := rfl
        have h1 : AdjP x k := Or.inr (by rw [hk] <;> omega)
        have h2 : AdjP k y := Or.inr (by rw [hk] <;> omega)
        have e1 : (delL a b).Adj (L x) (L k) := by
          refine delL_adj_LL.2 ⟨h1, ?_, ?_⟩
          · rintro ⟨hxa, hkb⟩
            have hkbv := congrArg Fin.val hkb
            omega
          · rintro ⟨hxb, hka⟩
            have hkav := congrArg Fin.val hka
            have ha0 : a.val ≠ 0 := by omega
            have hyprev : y = prevFin a := by ext; rw [prevFin_val ha0]; omega
            exact hprev2 ⟨ha0, hxb, hyprev⟩
        have e2 : (delL a b).Adj (L k) (L y) := by
          refine delL_adj_LL.2 ⟨h2, ?_, ?_⟩
          · rintro ⟨hka, hyb⟩
            have hkav := congrArg Fin.val hka
            omega
          · rintro ⟨hkb, hya⟩
            have hkbv := congrArg Fin.val hkb
            have hb : b.val + 1 < n := by omega
            have hxnext : x = nextFin b := by ext; rw [nextFin_val hb]; omega
            exact hnext2 ⟨hb, hxnext, hya⟩
        exact edist_le_two e1 e2
    · rw [if_neg htwo]
      exact edist_le_three (delL_adj_LR.2 rfl) (delL_adj_RR.2 ⟨hxy, hadj⟩) (delL_adj_RL.2 rfl)

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 2000000 in
lemma match_left_point (hn : 5 ≤ n) {a b : Fin n} (hab1 : a.val + 1 = b.val)
    {x y : Fin n} (hxy : x ≠ y) :
    weight ((G n).edist (L x) (L y)) - deltaLeft a b (L x) (L y) ≤
      weight ((delL a b).edist (L x) (L y)) := by
  have hab_ne : a ≠ b := by intro h; have hv := congrArg Fin.val h; omega
  have hprev : prevFin a ≠ b := by
    intro hh; have hv := congrArg Fin.val hh
    by_cases ha : a.val = 0
    · rw [prevFin, dif_pos ha] at hv; omega
    · rw [prevFin_val ha] at hv; omega
  have hnext : nextFin b ≠ a := by
    intro hh; have hv := congrArg Fin.val hh
    by_cases hb : b.val + 1 < n
    · rw [nextFin_val hb] at hv; omega
    · rw [nextFin, dif_neg hb] at hv; omega
  have hpn : prevFin a ≠ nextFin b := by
    intro hh; have hv := congrArg Fin.val hh
    by_cases ha : a.val = 0
    · rw [prevFin, dif_pos ha] at hv
      by_cases hb : b.val + 1 < n
      · rw [nextFin_val hb] at hv; omega
      · rw [nextFin, dif_neg hb] at hv; omega
    · rw [prevFin_val ha] at hv
      by_cases hb : b.val + 1 < n
      · rw [nextFin_val hb] at hv; omega
      · rw [nextFin, dif_neg hb] at hv; omega
  by_cases c1 : x = a ∧ y = b
  · rw [c1.1, c1.2]
    have hδ : deltaLeft a b (L a) (L b) = 7/16 := by simp [deltaLeft, hab_ne]
    rw [hδ]
    have hd : (G n).edist (L a) (L b) = 1 := by
      rw [edist_LL, if_neg hab_ne, if_pos (Or.inl hab1)]
    have hw : (delL a b).edist (L a) (L b) ≤ 4 := delL_walk4_deleted hn hab1
    calc weight ((G n).edist (L a) (L b)) - 7/16 = weight 4 := by
          rw [hd, weight_one, weight_four]; norm_num
      _ ≤ weight ((delL a b).edist (L a) (L b)) := weight_anti hw
  · by_cases c2 : x = b ∧ y = a
    · rw [c2.1, c2.2]
      have hδ : deltaLeft a b (L b) (L a) = 7/16 := by simp [deltaLeft, hab_ne, hab_ne.symm]
      rw [hδ]
      have hd : (G n).edist (L b) (L a) = 1 := by
        rw [edist_LL, if_neg (Ne.symm hab_ne), if_pos (Or.inr hab1)]
      have hw : (delL a b).edist (L b) (L a) ≤ 4 := by
        rw [SimpleGraph.edist_comm]
        exact delL_walk4_deleted hn hab1
      calc weight ((G n).edist (L b) (L a)) - 7/16 = weight 4 := by
            rw [hd, weight_one, weight_four]; norm_num
        _ ≤ weight ((delL a b).edist (L b) (L a)) := weight_anti hw
    · by_cases c3 : a.val ≠ 0 ∧ x = prevFin a ∧ y = b
      · rw [c3.2.1, c3.2.2]
        have hp : (prevFin a).val = a.val - 1 := prevFin_val c3.1
        have hδ : deltaLeft a b (L (prevFin a)) (L b) = 1/8 := by
          have hpa : prevFin a ≠ a := by
            intro hh; have hv := congrArg Fin.val hh; rw [hp] at hv; omega
          simp [deltaLeft, hab_ne, hprev, hnext, hpa, hpn, c3.1]
        rw [hδ]
        have hd : (G n).edist (L (prevFin a)) (L b) = 2 := by
          have htwo : (prevFin a).val + 2 = b.val := by rw [hp]; omega
          have hnadj : ¬ AdjP (prevFin a) b := by unfold AdjP; omega
          rw [edist_LL, if_neg hprev, if_neg hnadj, if_pos (Or.inl htwo)]
        have hw : (delL a b).edist (L (prevFin a)) (L b) ≤ 3 :=
          delL_walk3_prev hn hab1 c3.1
        calc weight ((G n).edist (L (prevFin a)) (L b)) - 1/8 = weight 3 := by
              rw [hd, weight_two, weight_three]; norm_num
          _ ≤ weight ((delL a b).edist (L (prevFin a)) (L b)) := weight_anti hw
      · by_cases c4 : a.val ≠ 0 ∧ x = b ∧ y = prevFin a
        · rw [c4.2.1, c4.2.2]
          have hp : (prevFin a).val = a.val - 1 := prevFin_val c4.1
          have hδ : deltaLeft a b (L b) (L (prevFin a)) = 1/8 := by
            have hpa : prevFin a ≠ a := by
              intro hh; have hv := congrArg Fin.val hh; rw [hp] at hv; omega
            simp [deltaLeft, hab_ne, hab_ne.symm, hprev, hprev.symm, hnext, c4.1, hpa]
          rw [hδ]
          have hd : (G n).edist (L b) (L (prevFin a)) = 2 := by
            rw [SimpleGraph.edist_comm]
            have htwo : (prevFin a).val + 2 = b.val := by rw [hp]; omega
            have hnadj : ¬ AdjP (prevFin a) b := by unfold AdjP; omega
            rw [edist_LL, if_neg hprev, if_neg hnadj, if_pos (Or.inl htwo)]
          have hw : (delL a b).edist (L b) (L (prevFin a)) ≤ 3 := by
            rw [SimpleGraph.edist_comm]
            exact delL_walk3_prev hn hab1 c4.1
          calc weight ((G n).edist (L b) (L (prevFin a))) - 1/8 = weight 3 := by
                rw [hd, weight_two, weight_three]; norm_num
            _ ≤ weight ((delL a b).edist (L b) (L (prevFin a))) := weight_anti hw
        · by_cases c5 : b.val + 1 < n ∧ x = a ∧ y = nextFin b
          · rw [c5.2.1, c5.2.2]
            have hpb : (nextFin b).val = b.val + 1 := nextFin_val c5.1
            have hδ : deltaLeft a b (L a) (L (nextFin b)) = 1/8 := by
              have hnb : nextFin b ≠ b := by
                intro hh; have hv := congrArg Fin.val hh; rw [hpb] at hv; omega
              simp [deltaLeft, hab_ne, hnext, hnb, c5.1]
            rw [hδ]
            have hd : (G n).edist (L a) (L (nextFin b)) = 2 := by
              have htwo : a.val + 2 = (nextFin b).val := by rw [hpb]; omega
              have hnadj : ¬ AdjP a (nextFin b) := by unfold AdjP; omega
              rw [edist_LL, if_neg hnext.symm, if_neg hnadj, if_pos (Or.inl htwo)]
            have hw : (delL a b).edist (L a) (L (nextFin b)) ≤ 3 :=
              delL_walk3_next hn hab1 c5.1
            calc weight ((G n).edist (L a) (L (nextFin b))) - 1/8 = weight 3 := by
                  rw [hd, weight_two, weight_three]; norm_num
              _ ≤ weight ((delL a b).edist (L a) (L (nextFin b))) := weight_anti hw
          · by_cases c6 : b.val + 1 < n ∧ x = nextFin b ∧ y = a
            · rw [c6.2.1, c6.2.2]
              have hpb : (nextFin b).val = b.val + 1 := nextFin_val c6.1
              have hδ : deltaLeft a b (L (nextFin b)) (L a) = 1/8 := by
                have hnb : nextFin b ≠ b := by
                  intro hh; have hv := congrArg Fin.val hh; rw [hpb] at hv; omega
                simp [deltaLeft, hab_ne, hab_ne.symm, hnext, hnext.symm, hnb, c6.1]
              rw [hδ]
              have hd : (G n).edist (L (nextFin b)) (L a) = 2 := by
                rw [SimpleGraph.edist_comm]
                have htwo : a.val + 2 = (nextFin b).val := by rw [hpb]; omega
                have hnadj : ¬ AdjP a (nextFin b) := by unfold AdjP; omega
                rw [edist_LL, if_neg hnext.symm, if_neg hnadj, if_pos (Or.inl htwo)]
              have hw : (delL a b).edist (L (nextFin b)) (L a) ≤ 3 := by
                rw [SimpleGraph.edist_comm]
                exact delL_walk3_next hn hab1 c6.1
              calc weight ((G n).edist (L (nextFin b)) (L a)) - 1/8 = weight 3 := by
                    rw [hd, weight_two, weight_three]; norm_num
                _ ≤ weight ((delL a b).edist (L (nextFin b)) (L a)) := weight_anti hw
            · -- delta = 0
              have hδ : deltaLeft a b (L x) (L y) = 0 := by
                simp [deltaLeft, c1, c2, c3, c4, c5, c6]
              rw [hδ]
              have hle := delL_LL_le_old hab1
                (fun h => c1 h) (fun h => c2 h)
                (fun h => c3 h) (fun h => c4 h)
                (fun h => c5 h) (fun h => c6 h) hxy
              have hsub : (G n).edist (L x) (L y) ≤ (delL a b).edist (L x) (L y) :=
                edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
              have heq : (delL a b).edist (L x) (L y) = (G n).edist (L x) (L y) :=
                le_antisymm hle hsub
              rw [heq]
              simp only [sub_zero]
              exact le_rfl

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma match_left_LR_point (hn : 5 ≤ n) {a b x y : Fin n} (hab1 : a.val + 1 = b.val) :
    weight ((G n).edist (L x) (R y)) - deltaLeft a b (L x) (R y) ≤
      weight ((delL a b).edist (L x) (R y)) := by
  have hab_ne : a ≠ b := by intro h; have hv := congrArg Fin.val h; omega
  by_cases c1 : x = a ∧ y = b
  · rw [c1.1, c1.2]
    have hδ : deltaLeft a b (L a) (R b) = 1/8 := by simp [deltaLeft]
    rw [hδ]
    have hd : (G n).edist (L a) (R b) = 2 := by
      rw [edist_LR, if_neg hab_ne]
    have hw : (delL a b).edist (L a) (R b) ≤ 3 := delL_walk3_LR_ab hn hab1
    calc weight ((G n).edist (L a) (R b)) - 1/8 = weight 3 := by
          rw [hd, weight_two, weight_three]; norm_num
      _ ≤ weight ((delL a b).edist (L a) (R b)) := weight_anti hw
  · by_cases c2 : x = b ∧ y = a
    · rw [c2.1, c2.2]
      have hδ : deltaLeft a b (L b) (R a) = 1/8 := by simp [deltaLeft, hab_ne, hab_ne.symm]
      rw [hδ]
      have hd : (G n).edist (L b) (R a) = 2 := by
        rw [edist_LR, if_neg (Ne.symm hab_ne)]
      have hw : (delL a b).edist (L b) (R a) ≤ 3 := delL_walk3_LR_ba hn hab1
      calc weight ((G n).edist (L b) (R a)) - 1/8 = weight 3 := by
            rw [hd, weight_two, weight_three]; norm_num
        _ ≤ weight ((delL a b).edist (L b) (R a)) := weight_anti hw
    · have hδ : deltaLeft a b (L x) (R y) = 0 := by simp [deltaLeft, c1, c2]
      rw [hδ]
      have hle := delL_LR_le_old (fun h => c1 h) (fun h => c2 h)
      have hsub : (G n).edist (L x) (R y) ≤ (delL a b).edist (L x) (R y) :=
        edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
      have heq : (delL a b).edist (L x) (R y) = (G n).edist (L x) (R y) :=
        le_antisymm hle hsub
      rw [heq]
      simp only [sub_zero]
      exact le_rfl

lemma match_left_RL_point (hn : 5 ≤ n) {a b x y : Fin n} (hab1 : a.val + 1 = b.val) :
    weight ((G n).edist (R x) (L y)) - deltaLeft a b (R x) (L y) ≤
      weight ((delL a b).edist (R x) (L y)) := by
  have hab_ne : a ≠ b := by intro h; have hv := congrArg Fin.val h; omega
  by_cases c1 : x = b ∧ y = a
  · rw [c1.1, c1.2]
    have hδ : deltaLeft a b (R b) (L a) = 1/8 := by simp [deltaLeft]
    rw [hδ]
    have hd : (G n).edist (R b) (L a) = 2 := by
      rw [edist_RL, if_neg (Ne.symm hab_ne)]
    have hw : (delL a b).edist (R b) (L a) ≤ 3 := delL_walk3_LR_rev hn hab1
    calc weight ((G n).edist (R b) (L a)) - 1/8 = weight 3 := by
          rw [hd, weight_two, weight_three]; norm_num
      _ ≤ weight ((delL a b).edist (R b) (L a)) := weight_anti hw
  · by_cases c2 : x = a ∧ y = b
    · rw [c2.1, c2.2]
      have hδ : deltaLeft a b (R a) (L b) = 1/8 := by simp [deltaLeft, hab_ne, hab_ne.symm]
      rw [hδ]
      have hd : (G n).edist (R a) (L b) = 2 := by
        rw [edist_RL, if_neg hab_ne]
      have hw : (delL a b).edist (R a) (L b) ≤ 3 := delL_walk3_RL_rev hn hab1
      calc weight ((G n).edist (R a) (L b)) - 1/8 = weight 3 := by
            rw [hd, weight_two, weight_three]; norm_num
        _ ≤ weight ((delL a b).edist (R a) (L b)) := weight_anti hw
    · have hδ : deltaLeft a b (R x) (L y) = 0 := by simp [deltaLeft, c1, c2]
      rw [hδ]
      have hle := delL_RL_le_old (a := a) (b := b) (x := x) (y := y)
        (fun h => c2 h) (fun h => c1 h)
      have hsub : (G n).edist (R x) (L y) ≤ (delL a b).edist (R x) (L y) :=
        edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
      have heq : (delL a b).edist (R x) (L y) = (G n).edist (R x) (L y) :=
        le_antisymm hle hsub
      rw [heq]
      simp only [sub_zero]
      exact le_rfl

lemma match_left_RR_point (hn : 5 ≤ n) {a b x y : Fin n} (hxy : x ≠ y) :
    weight ((G n).edist (R x) (R y)) - deltaLeft a b (R x) (R y) ≤
      weight ((delL a b).edist (R x) (R y)) := by
  have hδ : deltaLeft a b (R x) (R y) = 0 := by simp [deltaLeft]
  rw [hδ]
  have hle := delL_RR_le_old hn (a := a) (b := b) hxy
  have hsub : (G n).edist (R x) (R y) ≤ (delL a b).edist (R x) (R y) :=
    edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
  have heq : (delL a b).edist (R x) (R y) = (G n).edist (R x) (R y) :=
    le_antisymm hle hsub
  rw [heq]
  simp only [sub_zero]
  exact le_rfl

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

abbrev delR (a b : Fin n) : SimpleGraph (Fin n ⊕ Fin n) := (G n).deleteEdges {s(R a, R b)}

lemma delR_adj_LL {a b x y : Fin n} : (delR a b).Adj (L x) (L y) ↔ AdjP x y := by
  rw [delR, delete_adj, adj_LL]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by simp [Sym2.eq_iff]⟩

lemma delR_adj_LR {a b x y : Fin n} : (delR a b).Adj (L x) (R y) ↔ x = y := by
  rw [delR, delete_adj, adj_LR]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by simp [Sym2.eq_iff]⟩

lemma delR_adj_RL {a b x y : Fin n} : (delR a b).Adj (R x) (L y) ↔ x = y := by
  rw [delR, delete_adj, adj_RL]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by simp [Sym2.eq_iff]⟩

lemma delR_adj_RR {a b x y : Fin n} :
    (delR a b).Adj (R x) (R y) ↔
      x ≠ y ∧ ¬ AdjP x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
  rw [delR, delete_adj, adj_RR]
  constructor
  · rintro ⟨⟨hxy, hna⟩, hne⟩
    refine ⟨hxy, hna, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; exact hne (by simp)
    · rintro ⟨rfl, rfl⟩; exact hne (by simp [Sym2.eq_swap])
  · rintro ⟨hxy, hna, h1, h2⟩
    refine ⟨⟨hxy, hna⟩, ?_⟩
    intro he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h1 ⟨Sum.inr.inj hx, Sum.inr.inj hy⟩
    · exact h2 ⟨Sum.inr.inj hx, Sum.inr.inj hy⟩

def deltaRight (a b : Fin n) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ
  | Sum.inl x, Sum.inl y =>
      if x = a ∧ y = b then 1/16 else if x = b ∧ y = a then 1/16 else 0
  | Sum.inl x, Sum.inr y =>
      if x = a ∧ y = b then 1/8 else if x = b ∧ y = a then 1/8 else 0
  | Sum.inr x, Sum.inl y =>
      if x = b ∧ y = a then 1/8 else if x = a ∧ y = b then 1/8 else 0
  | Sum.inr x, Sum.inr y =>
      if x = a ∧ y = b then 1/4
      else if x = b ∧ y = a then 1/4
      else 0

lemma deltaRight_self {a b : Fin n} (hab : a ≠ b) (u : Fin n ⊕ Fin n) :
    deltaRight a b u u = 0 := by
  rcases u with x | x
  · simp only [deltaRight]
    by_cases h : x = a
    · have h2 : ¬ x = b := by intro hh; exact hab (h.symm.trans hh)
      simp [h, h2, hab]
    · simp [h]
  · simp only [deltaRight]
    by_cases h : x = a
    · have h2 : ¬ x = b := by intro hh; exact hab (h.symm.trans hh)
      simp [h, h2, hab]
    · simp [h]


lemma card_image_six_le {n : ℕ} (f : Fin 6 → Fin n) :
    (Finset.univ.image f).card ≤ 6 := by
  calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin 6)).card :=
        Finset.card_image_le
    _ = 6 := by simp

lemma exists_far_vertices {n : ℕ} (hn : 7 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    ∃ k : Fin n, k ≠ a ∧ k ≠ b ∧ ¬ AdjP k a ∧ ¬ AdjP k b := by
  let f : Fin 6 → Fin n := ![prevFin a, a, nextFin a, prevFin b, b, nextFin b]
  let E : Finset (Fin n) := Finset.univ.image f
  have hE : E.card ≤ 6 := card_image_six_le f
  have hlt : E.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hprev_a : k ≠ prevFin a := fun h => hk (by
    refine Finset.mem_image.2 ⟨⟨0, by norm_num⟩, Finset.mem_univ _, ?_⟩
    simpa [f] using h.symm)
  have ha : k ≠ a := fun h => hk (by
    refine Finset.mem_image.2 ⟨⟨1, by norm_num⟩, Finset.mem_univ _, ?_⟩
    simpa [f] using h.symm)
  have hnext_a : k ≠ nextFin a := fun h => hk (by
    refine Finset.mem_image.2 ⟨⟨2, by norm_num⟩, Finset.mem_univ _, ?_⟩
    simpa [f] using h.symm)
  have hprev_b : k ≠ prevFin b := fun h => hk (by
    refine Finset.mem_image.2 ⟨⟨3, by norm_num⟩, Finset.mem_univ _, ?_⟩
    simpa [f] using h.symm)
  have hb : k ≠ b := fun h => hk (by
    refine Finset.mem_image.2 ⟨⟨4, by norm_num⟩, Finset.mem_univ _, ?_⟩
    simpa [f] using h.symm)
  have hnext_b : k ≠ nextFin b := fun h => hk (by
    refine Finset.mem_image.2 ⟨⟨5, by norm_num⟩, Finset.mem_univ _, ?_⟩
    simpa [f] using h.symm)
  have hna : ¬ AdjP k a := by
    intro hh
    rcases hh with hh | hh
    · by_cases ha0 : a.val = 0
      · omega
      · have hkp : k = prevFin a := by ext; rw [prevFin_val ha0]; omega
        exact hprev_a hkp
    · have ha' : a.val + 1 < n := by omega
      have hkp : k = nextFin a := by ext; rw [nextFin_val ha']; omega
      exact hnext_a hkp
  have hnb : ¬ AdjP k b := by
    intro hh
    rcases hh with hh | hh
    · by_cases hb0 : b.val = 0
      · omega
      · have hkp : k = prevFin b := by ext; rw [prevFin_val hb0]; omega
        exact hprev_b hkp
    · have hb' : b.val + 1 < n := by omega
      have hkp : k = nextFin b := by ext; rw [nextFin_val hb']; omega
      exact hnext_b hkp
  exact ⟨k, ha, hb, hna, hnb⟩

lemma exists_common_R {n : ℕ} (hn : 7 ≤ n) {x y : Fin n} (hxy : AdjP x y) (a b : Fin n) :
    ∃ k : Fin n, k ≠ x ∧ k ≠ y ∧ k ≠ a ∧ k ≠ b ∧ ¬ AdjP k x ∧ ¬ AdjP k y := by
  rcases hxy with hxy | hxy
  · -- x+1=y
    let f : Fin 6 → Fin n := ![prevFin x, x, nextFin x, nextFin y, a, b]
    let E : Finset (Fin n) := Finset.univ.image f
    have hE : E.card ≤ 6 := card_image_six_le f
    have hlt : E.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hprev_x : k ≠ prevFin x := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨0, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hx : k ≠ x := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨1, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hnext_x : k ≠ nextFin x := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨2, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hnext_y : k ≠ nextFin y := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨3, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have ha : k ≠ a := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨4, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hb : k ≠ b := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨5, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hxnext : nextFin x = y := by ext; rw [nextFin_val (by omega)]; omega
    have hky : k ≠ y := fun h => hnext_x (h.trans hxnext.symm)
    have h1 : ¬ AdjP k x := by
      intro hh
      rcases hh with hh | hh
      · by_cases hx0 : x.val = 0
        · omega
        · have hkp : k = prevFin x := by ext; rw [prevFin_val hx0]; omega
          exact hprev_x hkp
      · have hx' : x.val + 1 < n := by omega
        have hkp : k = nextFin x := by ext; rw [nextFin_val hx']; omega
        exact hnext_x hkp
    have h2 : ¬ AdjP k y := by
      intro hh
      rcases hh with hh | hh
      · have hy0 : y.val ≠ 0 := by omega
        have hkp : k = prevFin y := by ext; rw [prevFin_val hy0]; omega
        have hprevx : prevFin y = x := by ext; rw [prevFin_val hy0]; omega
        exact hx (hkp.trans hprevx)
      · have hy' : y.val + 1 < n := by omega
        have hkp : k = nextFin y := by ext; rw [nextFin_val hy']; omega
        exact hnext_y hkp
    exact ⟨k, hx, hky, ha, hb, h1, h2⟩
  · -- y+1=x
    let f : Fin 6 → Fin n := ![prevFin y, y, nextFin y, nextFin x, a, b]
    let E : Finset (Fin n) := Finset.univ.image f
    have hE : E.card ≤ 6 := card_image_six_le f
    have hlt : E.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hprev_y : k ≠ prevFin y := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨0, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hy : k ≠ y := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨1, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hnext_y : k ≠ nextFin y := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨2, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hnext_x : k ≠ nextFin x := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨3, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have ha : k ≠ a := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨4, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hb : k ≠ b := fun h => hk (by
      refine Finset.mem_image.2 ⟨⟨5, by norm_num⟩, Finset.mem_univ _, ?_⟩
      simpa [f] using h.symm)
    have hynext : nextFin y = x := by ext; rw [nextFin_val (by omega)]; omega
    have hkx : k ≠ x := fun h => hnext_y (h.trans hynext.symm)
    have h2 : ¬ AdjP k y := by
      intro hh
      rcases hh with hh | hh
      · by_cases hy0 : y.val = 0
        · omega
        · have hkp : k = prevFin y := by ext; rw [prevFin_val hy0]; omega
          exact hprev_y hkp
      · have hy' : y.val + 1 < n := by omega
        have hkp : k = nextFin y := by ext; rw [nextFin_val hy']; omega
        exact hnext_y hkp
    have h1 : ¬ AdjP k x := by
      intro hh
      rcases hh with hh | hh
      · have hx0 : x.val ≠ 0 := by omega
        have hkp : k = prevFin x := by ext; rw [prevFin_val hx0]; omega
        have hprevy : prevFin x = y := by ext; rw [prevFin_val hx0]; omega
        exact hy (hkp.trans hprevy)
      · have hx' : x.val + 1 < n := by omega
        have hkp : k = nextFin x := by ext; rw [nextFin_val hx']; omega
        exact hnext_x hkp
    exact ⟨k, hkx, hy, ha, hb, h1, h2⟩

lemma delR_walk4_RR (hn : 5 ≤ n) {a b : Fin n} (hab : a.val + 2 ≤ b.val) :
    (delR a b).edist (R a) (R b) ≤ 4 := by
  by_cases hb : b.val = a.val + 2
  · let k : Fin n := ⟨a.val + 1, by omega⟩
    have hk : (k:ℕ) = a.val + 1 := rfl
    have e1 : (delR a b).Adj (R a) (L a) := delR_adj_RL.2 rfl
    have e2 : (delR a b).Adj (L a) (L k) := delR_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
    have e3 : (delR a b).Adj (L k) (L b) := delR_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
    have e4 : (delR a b).Adj (L b) (R b) := delR_adj_LR.2 rfl
    exact edist_le_four e1 e2 e3 e4
  · let k : Fin n := ⟨a.val + 1, by omega⟩
    have hk : (k:ℕ) = a.val + 1 := rfl
    have hkb : k ≠ b := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv; omega
    have hnadj : ¬ AdjP k b := by
      intro hh; have hv : k.val + 1 = b.val ∨ b.val + 1 = k.val := hh
      rw [hk] at hv; omega
    have e1 : (delR a b).Adj (R a) (L a) := delR_adj_RL.2 rfl
    have e2 : (delR a b).Adj (L a) (L k) := delR_adj_LL.2 (Or.inl (by rw [hk] <;> omega))
    have e3 : (delR a b).Adj (L k) (R k) := delR_adj_LR.2 rfl
    have e4 : (delR a b).Adj (R k) (R b) := by
      refine delR_adj_RR.2 ⟨hkb, hnadj, ?_, ?_⟩
      · rintro ⟨hka, -⟩
        have hv := congrArg Fin.val hka
        rw [hk] at hv
        omega
      · rintro ⟨hkb', -⟩
        exact hkb hkb'
    exact edist_le_four e1 e2 e3 e4

lemma delR_walk4_LL (hn : 5 ≤ n) {a b : Fin n} (hab : a.val + 2 ≤ b.val) :
    (delR a b).edist (L a) (L b) ≤ 4 := by
  by_cases hb : b.val ≤ a.val + 3
  · have hcases : b.val = a.val + 2 ∨ b.val = a.val + 3 := by omega
    rcases hcases with h | h
    · let k : Fin n := ⟨a.val + 1, by omega⟩
      have hk : (k:ℕ) = a.val + 1 := rfl
      have e1 : (delR a b).Adj (L a) (L k) := delR_adj_LL.2 (AdjP_of_val (by rw [hk]))
      have e2 : (delR a b).Adj (L k) (L b) := delR_adj_LL.2 (AdjP_of_val (by rw [hk]; omega))
      exact (edist_le_two e1 e2).trans (by norm_num : (2:ℕ∞) ≤ 4)
    · let k1 : Fin n := ⟨a.val + 1, by omega⟩
      let k2 : Fin n := ⟨a.val + 2, by omega⟩
      have hk1 : (k1:ℕ) = a.val + 1 := rfl
      have hk2 : (k2:ℕ) = a.val + 2 := rfl
      have e1 : (delR a b).Adj (L a) (L k1) := delR_adj_LL.2 (AdjP_of_val (by rw [hk1]))
      have e2 : (delR a b).Adj (L k1) (L k2) := delR_adj_LL.2 (AdjP_of_val (by rw [hk1, hk2]))
      have e3 : (delR a b).Adj (L k2) (L b) := delR_adj_LL.2 (AdjP_of_val (by rw [hk2]; omega))
      exact (edist_le_three e1 e2 e3).trans (by norm_num : (3:ℕ∞) ≤ 4)
  · have hb4 : a.val + 4 ≤ b.val := by omega
    let k : Fin n := ⟨a.val + 1, by omega⟩
    have hk : (k:ℕ) = a.val + 1 := rfl
    have hkb : k ≠ b := by intro hh; have hv := congrArg Fin.val hh; rw [hk] at hv; omega
    have hnadj : ¬ AdjP k b := by
      intro hh; have hv : k.val + 1 = b.val ∨ b.val + 1 = k.val := hh
      rw [hk] at hv; omega
    have e1 : (delR a b).Adj (L a) (L k) := delR_adj_LL.2 (AdjP_of_val (by rw [hk]))
    have e2 : (delR a b).Adj (L k) (R k) := delR_adj_LR.2 rfl
    have e3 : (delR a b).Adj (R k) (R b) := by
      refine delR_adj_RR.2 ⟨hkb, by unfold AdjP; omega, ?_, ?_⟩
      · rintro ⟨hka, -⟩
        have hv := congrArg Fin.val hka
        rw [hk] at hv
        omega
      · rintro ⟨hkb', -⟩
        exact hkb hkb'
    have e4 : (delR a b).Adj (R b) (L b) := delR_adj_RL.2 rfl
    exact edist_le_four e1 e2 e3 e4

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma delR_walk2_LL {a b : Fin n} (h : b.val = a.val + 2) :
    (delR a b).edist (L a) (L b) ≤ 2 := by
  let k : Fin n := ⟨a.val + 1, by omega⟩
  have hk : (k:ℕ) = a.val + 1 := rfl
  exact edist_le_two (delR_adj_LL.2 (AdjP_of_val (by rw [hk])))
    (delR_adj_LL.2 (AdjP_of_val (by rw [hk]; omega)))

lemma delR_walk3_LL {a b : Fin n} (h : b.val = a.val + 3) :
    (delR a b).edist (L a) (L b) ≤ 3 := by
  let k1 : Fin n := ⟨a.val + 1, by omega⟩
  have hk1 : (k1:ℕ) = a.val + 1 := rfl
  let k2 : Fin n := ⟨k1.val + 1, by omega⟩
  have hk2 : (k2:ℕ) = k1.val + 1 := rfl
  exact edist_le_three (delR_adj_LL.2 (AdjP_of_val (by rw [hk1])))
    (delR_adj_LL.2 (Or.inl rfl))
    (delR_adj_LL.2 (AdjP_of_val (by rw [hk2, hk1]; omega)))

lemma delR_LL_le_old {a b x y : Fin n}
    (hdel1 : ¬ (x = a ∧ y = b)) (hdel2 : ¬ (x = b ∧ y = a)) (hxy : x ≠ y) :
    (delR a b).edist (L x) (L y) ≤ (G n).edist (L x) (L y) := by
  rw [edist_LL, if_neg hxy]
  by_cases hadj : AdjP x y
  · rw [if_pos hadj]
    exact le_of_eq (edist_eq_one_iff_adj.2 (delR_adj_LL.2 hadj))
  · rw [if_neg hadj]
    by_cases htwo : TwoP x y
    · rw [if_pos htwo]
      rcases htwo with h | h
      · let k : Fin n := ⟨x.val + 1, by omega⟩
        have hk : (k:ℕ) = x.val + 1 := rfl
        exact edist_le_two (delR_adj_LL.2 (AdjP_of_val (by rw [hk])))
          (delR_adj_LL.2 (AdjP_of_val (by rw [hk]; omega)))
      · let k : Fin n := ⟨y.val + 1, by omega⟩
        have hk : (k:ℕ) = y.val + 1 := rfl
        exact edist_le_two (delR_adj_LL.2 (AdjP_of_val' (by rw [hk]; omega)))
          (delR_adj_LL.2 (AdjP_of_val' (by rw [hk])))
    · rw [if_neg htwo]
      exact edist_le_three (delR_adj_LR.2 rfl)
        (delR_adj_RR.2 ⟨hxy, hadj, hdel1, hdel2⟩) (delR_adj_RL.2 rfl)

lemma delR_LR_le_old {a b x y : Fin n}
    (hdel1 : ¬ (x = a ∧ y = b)) (hdel2 : ¬ (x = b ∧ y = a)) :
    (delR a b).edist (L x) (R y) ≤ (G n).edist (L x) (R y) := by
  rw [edist_LR]
  by_cases hxy : x = y
  · rw [if_pos hxy]
    exact le_of_eq (edist_eq_one_iff_adj.2 (delR_adj_LR.2 hxy))
  · rw [if_neg hxy]
    by_cases hadj : AdjP x y
    · exact edist_le_two (delR_adj_LL.2 hadj) (delR_adj_LR.2 rfl)
    · exact edist_le_two (delR_adj_LR.2 rfl)
        (delR_adj_RR.2 ⟨hxy, hadj, hdel1, hdel2⟩)

lemma delR_RL_le_old {a b x y : Fin n}
    (hdel1 : ¬ (x = a ∧ y = b)) (hdel2 : ¬ (x = b ∧ y = a)) :
    (delR a b).edist (R x) (L y) ≤ (G n).edist (R x) (L y) := by
  have h1c : (delR a b).edist (R x) (L y) = (delR a b).edist (L y) (R x) :=
    SimpleGraph.edist_comm
  have h2c : (G n).edist (R x) (L y) = (G n).edist (L y) (R x) :=
    SimpleGraph.edist_comm
  rw [h1c, h2c]
  exact delR_LR_le_old (a := a) (b := b) (x := y) (y := x)
    (by rintro ⟨hy, hx⟩; exact hdel2 ⟨hx, hy⟩)
    (by rintro ⟨hy, hx⟩; exact hdel1 ⟨hx, hy⟩)

lemma delR_RR_le_old (hn : 7 ≤ n) {a b x y : Fin n} (hab : a ≠ b)
    (hdel1 : ¬ (x = a ∧ y = b)) (hdel2 : ¬ (x = b ∧ y = a)) (hxy : x ≠ y) :
    (delR a b).edist (R x) (R y) ≤ (G n).edist (R x) (R y) := by
  rw [edist_RR (show 5 ≤ n by omega), if_neg hxy]
  by_cases hadj : AdjP x y
  · rw [if_pos hadj]
    obtain ⟨k, hkx, hky, hka, hkbb, h1, h2⟩ := exists_common_R hn hadj a b
    have e1 : (delR a b).Adj (R x) (R k) := by
      refine delR_adj_RR.2 ⟨fun h => hkx h.symm, not_adjP_symm (i := x) (j := k) h1, ?_, ?_⟩
      · rintro ⟨-, hkb'⟩; exact hkbb hkb'
      · rintro ⟨-, hka'⟩; exact hka hka'
    have e2 : (delR a b).Adj (R k) (R y) := by
      refine delR_adj_RR.2 ⟨hky, h2, ?_, ?_⟩
      · rintro ⟨hka', -⟩; exact hka hka'
      · rintro ⟨hkb', -⟩; exact hkbb hkb'
    exact edist_le_two e1 e2
  · rw [if_neg hadj]
    exact le_of_eq (edist_eq_one_iff_adj.2 (delR_adj_RR.2 ⟨hxy, hadj, hdel1, hdel2⟩))

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma delR_walk2_RR (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) (hab2 : a.val + 2 ≤ b.val) :
    (delR a b).edist (R a) (R b) ≤ 2 := by
  obtain ⟨k, hka, hkb, hna, hnb⟩ := exists_far_vertices hn a b hab
  have e1 : (delR a b).Adj (R a) (R k) := by
    refine delR_adj_RR.2 ⟨Ne.symm hka, not_adjP_symm (i := a) (j := k) hna, ?_, ?_⟩
    · rintro ⟨-, hkb'⟩; exact hkb hkb'
    · rintro ⟨-, hka'⟩; exact hka hka'
  have e2 : (delR a b).Adj (R k) (R b) := by
    refine delR_adj_RR.2 ⟨hkb, hnb, ?_, ?_⟩
    · rintro ⟨hka', -⟩; exact hka hka'
    · rintro ⟨hkb', -⟩; exact hkb hkb'
  exact edist_le_two e1 e2

lemma delR_walk3_cross1 (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    (delR a b).edist (L a) (R b) ≤ 3 := by
  obtain ⟨k, hka, hkb, hna, hnb⟩ := exists_far_vertices hn a b hab
  have e1 : (delR a b).Adj (L a) (R a) := delR_adj_LR.2 rfl
  have e2 : (delR a b).Adj (R a) (R k) := by
    refine delR_adj_RR.2 ⟨Ne.symm hka, not_adjP_symm (i := a) (j := k) hna, ?_, ?_⟩
    · rintro ⟨-, hkb'⟩; exact hkb hkb'
    · rintro ⟨-, hka'⟩; exact hka hka'
  have e3 : (delR a b).Adj (R k) (R b) := by
    refine delR_adj_RR.2 ⟨hkb, hnb, ?_, ?_⟩
    · rintro ⟨hka', -⟩; exact hka hka'
    · rintro ⟨hkb', -⟩; exact hkb hkb'
  exact edist_le_three e1 e2 e3

lemma delR_walk3_cross2 (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    (delR a b).edist (R b) (L a) ≤ 3 := by
  rw [SimpleGraph.edist_comm]
  exact delR_walk3_cross1 hn hab

lemma delR_walk3_cross3 (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    (delR a b).edist (L b) (R a) ≤ 3 := by
  obtain ⟨k, hka, hkb, hna, hnb⟩ := exists_far_vertices hn a b hab
  have e1 : (delR a b).Adj (L b) (R b) := delR_adj_LR.2 rfl
  have e2 : (delR a b).Adj (R b) (R k) := by
    refine delR_adj_RR.2 ⟨Ne.symm hkb, not_adjP_symm (i := b) (j := k) hnb, ?_, ?_⟩
    · rintro ⟨hba, -⟩; exact hab hba.symm
    · rintro ⟨-, hka'⟩; exact hka hka'
  have e3 : (delR a b).Adj (R k) (R a) := by
    refine delR_adj_RR.2 ⟨hka, hna, ?_, ?_⟩
    · rintro ⟨hka', -⟩; exact hka hka'
    · rintro ⟨hkb', -⟩; exact hkb hkb'
  exact edist_le_three e1 e2 e3

lemma delR_walk3_cross4 (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    (delR a b).edist (R a) (L b) ≤ 3 := by
  rw [SimpleGraph.edist_comm]
  exact delR_walk3_cross3 hn hab

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
lemma sum_deltaRight {a b : Fin n} (hab : a ≠ b) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, deltaRight a b u v ≤ (9/8 : ℚ) := by
  let T1 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L a ∧ v = L b then 1/16 else 0
  let T2 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L b ∧ v = L a then 1/16 else 0
  let T3 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L a ∧ v = R b then 1/8 else 0
  let T4 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = L b ∧ v = R a then 1/8 else 0
  let T5 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = R b ∧ v = L a then 1/8 else 0
  let T6 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = R a ∧ v = L b then 1/8 else 0
  let T7 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = R a ∧ v = R b then 1/4 else 0
  let T8 : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ :=
    fun u v => if u = R b ∧ v = R a then 1/4 else 0
  have hT1n : ∀ u v, 0 ≤ T1 u v := by intro u v; unfold T1; split_ifs <;> norm_num
  have hT2n : ∀ u v, 0 ≤ T2 u v := by intro u v; unfold T2; split_ifs <;> norm_num
  have hT3n : ∀ u v, 0 ≤ T3 u v := by intro u v; unfold T3; split_ifs <;> norm_num
  have hT4n : ∀ u v, 0 ≤ T4 u v := by intro u v; unfold T4; split_ifs <;> norm_num
  have hT5n : ∀ u v, 0 ≤ T5 u v := by intro u v; unfold T5; split_ifs <;> norm_num
  have hT6n : ∀ u v, 0 ≤ T6 u v := by intro u v; unfold T6; split_ifs <;> norm_num
  have hT7n : ∀ u v, 0 ≤ T7 u v := by intro u v; unfold T7; split_ifs <;> norm_num
  have hT8n : ∀ u v, 0 ≤ T8 u v := by intro u v; unfold T8; split_ifs <;> norm_num
  have hle : ∀ u v, deltaRight a b u v ≤
      T1 u v + T2 u v + T3 u v + T4 u v + T5 u v + T6 u v + T7 u v + T8 u v := by
    intro u v
    rcases u with x | x <;> rcases v with y | y
    · by_cases c1 : x = a ∧ y = b
      · have hd : deltaRight a b (L x) (L y) = 1/16 := by simp [deltaRight, c1]
        have ht : T1 (L x) (L y) = 1/16 := by simp [T1, c1]
        rw [hd, ht]
        linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT3n (L x) (L y), hT4n (L x) (L y),
          hT5n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y)]
      · by_cases c2 : x = b ∧ y = a
        · have hd : deltaRight a b (L x) (L y) = 1/16 := by simp [deltaRight, c1, c2]
          have ht : T2 (L x) (L y) = 1/16 := by simp [T2, c2]
          rw [hd, ht]
          linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT3n (L x) (L y), hT4n (L x) (L y),
            hT5n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y)]
        · have hd : deltaRight a b (L x) (L y) = 0 := by simp [deltaRight, c1, c2]
          rw [hd]
          linarith [hT1n (L x) (L y), hT2n (L x) (L y), hT3n (L x) (L y), hT4n (L x) (L y),
            hT5n (L x) (L y), hT6n (L x) (L y), hT7n (L x) (L y), hT8n (L x) (L y)]
    · by_cases c1 : x = a ∧ y = b
      · have hd : deltaRight a b (L x) (R y) = 1/8 := by simp [deltaRight, c1]
        have ht : T3 (L x) (R y) = 1/8 := by simp [T3, c1]
        rw [hd, ht]
        linarith [hT1n (L x) (R y), hT2n (L x) (R y), hT3n (L x) (R y), hT4n (L x) (R y),
          hT5n (L x) (R y), hT6n (L x) (R y), hT7n (L x) (R y), hT8n (L x) (R y)]
      · by_cases c2 : x = b ∧ y = a
        · have hd : deltaRight a b (L x) (R y) = 1/8 := by simp [deltaRight, c1, c2]
          have ht : T4 (L x) (R y) = 1/8 := by simp [T4, c2]
          rw [hd, ht]
          linarith [hT1n (L x) (R y), hT2n (L x) (R y), hT3n (L x) (R y), hT4n (L x) (R y),
            hT5n (L x) (R y), hT6n (L x) (R y), hT7n (L x) (R y), hT8n (L x) (R y)]
        · have hd : deltaRight a b (L x) (R y) = 0 := by simp [deltaRight, c1, c2]
          rw [hd]
          linarith [hT1n (L x) (R y), hT2n (L x) (R y), hT3n (L x) (R y), hT4n (L x) (R y),
            hT5n (L x) (R y), hT6n (L x) (R y), hT7n (L x) (R y), hT8n (L x) (R y)]
    · by_cases c1 : x = b ∧ y = a
      · have hd : deltaRight a b (R x) (L y) = 1/8 := by simp [deltaRight, c1]
        have ht : T5 (R x) (L y) = 1/8 := by simp [T5, c1]
        rw [hd, ht]
        linarith [hT1n (R x) (L y), hT2n (R x) (L y), hT3n (R x) (L y), hT4n (R x) (L y),
          hT5n (R x) (L y), hT6n (R x) (L y), hT7n (R x) (L y), hT8n (R x) (L y)]
      · by_cases c2 : x = a ∧ y = b
        · have hd : deltaRight a b (R x) (L y) = 1/8 := by simp [deltaRight, c1, c2]
          have ht : T6 (R x) (L y) = 1/8 := by simp [T6, c2]
          rw [hd, ht]
          linarith [hT1n (R x) (L y), hT2n (R x) (L y), hT3n (R x) (L y), hT4n (R x) (L y),
            hT5n (R x) (L y), hT6n (R x) (L y), hT7n (R x) (L y), hT8n (R x) (L y)]
        · have hd : deltaRight a b (R x) (L y) = 0 := by simp [deltaRight, c1, c2]
          rw [hd]
          linarith [hT1n (R x) (L y), hT2n (R x) (L y), hT3n (R x) (L y), hT4n (R x) (L y),
            hT5n (R x) (L y), hT6n (R x) (L y), hT7n (R x) (L y), hT8n (R x) (L y)]
    · by_cases c1 : x = a ∧ y = b
      · have hd : deltaRight a b (R x) (R y) = 1/4 := by simp [deltaRight, c1]
        have ht : T7 (R x) (R y) = 1/4 := by simp [T7, c1]
        rw [hd, ht]
        linarith [hT1n (R x) (R y), hT2n (R x) (R y), hT3n (R x) (R y), hT4n (R x) (R y),
          hT5n (R x) (R y), hT6n (R x) (R y), hT7n (R x) (R y), hT8n (R x) (R y)]
      · by_cases c2 : x = b ∧ y = a
        · have hd : deltaRight a b (R x) (R y) = 1/4 := by simp [deltaRight, c1, c2]
          have ht : T8 (R x) (R y) = 1/4 := by simp [T8, c2]
          rw [hd, ht]
          linarith [hT1n (R x) (R y), hT2n (R x) (R y), hT3n (R x) (R y), hT4n (R x) (R y),
            hT5n (R x) (R y), hT6n (R x) (R y), hT7n (R x) (R y), hT8n (R x) (R y)]
        · have hd : deltaRight a b (R x) (R y) = 0 := by simp [deltaRight, c1, c2]
          rw [hd]
          linarith [hT1n (R x) (R y), hT2n (R x) (R y), hT3n (R x) (R y), hT4n (R x) (R y),
            hT5n (R x) (R y), hT6n (R x) (R y), hT7n (R x) (R y), hT8n (R x) (R y)]
  calc ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, deltaRight a b u v
      ≤ ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
          (T1 u v + T2 u v + T3 u v + T4 u v + T5 u v + T6 u v + T7 u v + T8 u v) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v _
        exact hle u v
    _ = 9/8 := by
        simp only [Finset.sum_add_distrib]
        have hT1 : (∑ u, ∑ v ∈ Finset.univ.erase u, T1 u v) = 1/16 :=
          sum_delta_pair (L a) (L b) (ne_L hab) (1/16)
        have hT2 : (∑ u, ∑ v ∈ Finset.univ.erase u, T2 u v) = 1/16 :=
          sum_delta_pair (L b) (L a) (ne_L (Ne.symm hab)) (1/16)
        have hT3 : (∑ u, ∑ v ∈ Finset.univ.erase u, T3 u v) = 1/8 :=
          sum_delta_pair (L a) (R b) (by simp) (1/8)
        have hT4 : (∑ u, ∑ v ∈ Finset.univ.erase u, T4 u v) = 1/8 :=
          sum_delta_pair (L b) (R a) (by simp) (1/8)
        have hT5 : (∑ u, ∑ v ∈ Finset.univ.erase u, T5 u v) = 1/8 :=
          sum_delta_pair (R b) (L a) (by simp) (1/8)
        have hT6 : (∑ u, ∑ v ∈ Finset.univ.erase u, T6 u v) = 1/8 :=
          sum_delta_pair (R a) (L b) (by simp) (1/8)
        have hT7 : (∑ u, ∑ v ∈ Finset.univ.erase u, T7 u v) = 1/4 :=
          sum_delta_pair (R a) (R b) (ne_R hab) (1/4)
        have hT8 : (∑ u, ∑ v ∈ Finset.univ.erase u, T8 u v) = 1/4 :=
          sum_delta_pair (R b) (R a) (ne_R (Ne.symm hab)) (1/4)
        rw [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8]
        norm_num

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
lemma match_right_LL_point (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) (hab2 : a.val + 2 ≤ b.val)
    {x y : Fin n} (hxy : x ≠ y) :
    weight ((G n).edist (L x) (L y)) - deltaRight a b (L x) (L y) ≤
      weight ((delR a b).edist (L x) (L y)) := by
  have hnadj : ¬ AdjP a b := by unfold AdjP; omega
  by_cases c1 : x = a ∧ y = b
  · rw [c1.1, c1.2]
    have hδ : deltaRight a b (L a) (L b) = 1/16 := by simp [deltaRight, hab]
    rw [hδ]
    by_cases hb2 : b.val = a.val + 2
    · have hd : (G n).edist (L a) (L b) = 2 := by
        rw [edist_LL, if_neg hab, if_neg hnadj, if_pos (Or.inl (by omega))]
      have hw : (delR a b).edist (L a) (L b) ≤ 2 := delR_walk2_LL hb2
      calc weight ((G n).edist (L a) (L b)) - 1/16 = (3/16 : ℚ) := by
            rw [hd, weight_two]; norm_num
        _ ≤ weight (2 : ℕ∞) := by rw [weight_two]; norm_num
        _ ≤ weight ((delR a b).edist (L a) (L b)) := weight_anti hw
    · by_cases hb3 : b.val = a.val + 3
      · have hd : (G n).edist (L a) (L b) = 3 := by
          rw [edist_LL, if_neg hab, if_neg hnadj, if_neg (by unfold TwoP; omega)]
        have hw : (delR a b).edist (L a) (L b) ≤ 3 := delR_walk3_LL hb3
        calc weight ((G n).edist (L a) (L b)) - 1/16 = (1/16 : ℚ) := by
              rw [hd, weight_three]; norm_num
          _ ≤ weight (3 : ℕ∞) := by rw [weight_three]; norm_num
          _ ≤ weight ((delR a b).edist (L a) (L b)) := weight_anti hw
      · have hb4 : a.val + 4 ≤ b.val := by omega
        have hd : (G n).edist (L a) (L b) = 3 := by
          rw [edist_LL, if_neg hab, if_neg hnadj, if_neg (by unfold TwoP; omega)]
        have hw : (delR a b).edist (L a) (L b) ≤ 4 := delR_walk4_LL (show 5 ≤ n by omega) hab2
        calc weight ((G n).edist (L a) (L b)) - 1/16 = (1/16 : ℚ) := by
              rw [hd, weight_three]; norm_num
          _ = weight (4 : ℕ∞) := by rw [weight_four]
          _ ≤ weight ((delR a b).edist (L a) (L b)) := weight_anti hw
  · by_cases c2 : x = b ∧ y = a
    · rw [c2.1, c2.2]
      have hδ : deltaRight a b (L b) (L a) = 1/16 := by simp [deltaRight, hab, hab.symm]
      rw [hδ]
      by_cases hb2 : b.val = a.val + 2
      · have hd : (G n).edist (L b) (L a) = 2 := by
          rw [SimpleGraph.edist_comm]
          rw [edist_LL, if_neg hab, if_neg (by unfold AdjP; omega),
            if_pos (Or.inl (by omega))]
        have hw : (delR a b).edist (L b) (L a) ≤ 2 := by
          rw [SimpleGraph.edist_comm]; exact delR_walk2_LL hb2
        calc weight ((G n).edist (L b) (L a)) - 1/16 = (3/16 : ℚ) := by
              rw [hd, weight_two]; norm_num
          _ ≤ weight (2 : ℕ∞) := by rw [weight_two]; norm_num
          _ ≤ weight ((delR a b).edist (L b) (L a)) := weight_anti hw
      · by_cases hb3 : b.val = a.val + 3
        · have hd : (G n).edist (L b) (L a) = 3 := by
            rw [SimpleGraph.edist_comm]
            rw [edist_LL, if_neg hab, if_neg (by unfold AdjP; omega),
              if_neg (by unfold TwoP; omega)]
          have hw : (delR a b).edist (L b) (L a) ≤ 3 := by
            rw [SimpleGraph.edist_comm]; exact delR_walk3_LL hb3
          calc weight ((G n).edist (L b) (L a)) - 1/16 = (1/16 : ℚ) := by
                rw [hd, weight_three]; norm_num
            _ ≤ weight (3 : ℕ∞) := by rw [weight_three]; norm_num
            _ ≤ weight ((delR a b).edist (L b) (L a)) := weight_anti hw
        · have hb4 : a.val + 4 ≤ b.val := by omega
          have hd : (G n).edist (L b) (L a) = 3 := by
            rw [SimpleGraph.edist_comm]
            rw [edist_LL, if_neg hab, if_neg (by unfold AdjP; omega),
              if_neg (by unfold TwoP; omega)]
          have hw : (delR a b).edist (L b) (L a) ≤ 4 := by
            rw [SimpleGraph.edist_comm]; exact delR_walk4_LL (show 5 ≤ n by omega) hab2
          calc weight ((G n).edist (L b) (L a)) - 1/16 = (1/16 : ℚ) := by
                rw [hd, weight_three]; norm_num
            _ = weight (4 : ℕ∞) := by rw [weight_four]
            _ ≤ weight ((delR a b).edist (L b) (L a)) := weight_anti hw
    · have hδ : deltaRight a b (L x) (L y) = 0 := by simp [deltaRight, c1, c2]
      rw [hδ]
      have hle := delR_LL_le_old (a := a) (b := b) (x := x) (y := y)
        (fun h => c1 h) (fun h => c2 h) hxy
      have hsub : (G n).edist (L x) (L y) ≤ (delR a b).edist (L x) (L y) :=
        edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
      have heq : (delR a b).edist (L x) (L y) = (G n).edist (L x) (L y) :=
        le_antisymm hle hsub
      rw [heq]
      simp only [sub_zero]
      exact le_rfl

lemma match_right_LR_point (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) (hab2 : a.val + 2 ≤ b.val)
    {x y : Fin n} :
    weight ((G n).edist (L x) (R y)) - deltaRight a b (L x) (R y) ≤
      weight ((delR a b).edist (L x) (R y)) := by
  by_cases c1 : x = a ∧ y = b
  · rw [c1.1, c1.2]
    have hδ : deltaRight a b (L a) (R b) = 1/8 := by simp [deltaRight]
    rw [hδ]
    have hd : (G n).edist (L a) (R b) = 2 := by rw [edist_LR, if_neg hab]
    have hw : (delR a b).edist (L a) (R b) ≤ 3 := delR_walk3_cross1 hn hab
    calc weight ((G n).edist (L a) (R b)) - 1/8 = (1/8 : ℚ) := by
          rw [hd, weight_two]; norm_num
      _ = weight (3 : ℕ∞) := by rw [weight_three]
      _ ≤ weight ((delR a b).edist (L a) (R b)) := weight_anti hw
  · by_cases c2 : x = b ∧ y = a
    · rw [c2.1, c2.2]
      have hδ : deltaRight a b (L b) (R a) = 1/8 := by simp [deltaRight, hab, hab.symm]
      rw [hδ]
      have hd : (G n).edist (L b) (R a) = 2 := by rw [edist_LR, if_neg (Ne.symm hab)]
      have hw : (delR a b).edist (L b) (R a) ≤ 3 := delR_walk3_cross3 hn hab
      calc weight ((G n).edist (L b) (R a)) - 1/8 = (1/8 : ℚ) := by
            rw [hd, weight_two]; norm_num
        _ = weight (3 : ℕ∞) := by rw [weight_three]
        _ ≤ weight ((delR a b).edist (L b) (R a)) := weight_anti hw
    · have hδ : deltaRight a b (L x) (R y) = 0 := by simp [deltaRight, c1, c2]
      rw [hδ]
      have hle := delR_LR_le_old (a := a) (b := b) (x := x) (y := y)
        (fun h => c1 h) (fun h => c2 h)
      have hsub : (G n).edist (L x) (R y) ≤ (delR a b).edist (L x) (R y) :=
        edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
      have heq : (delR a b).edist (L x) (R y) = (G n).edist (L x) (R y) :=
        le_antisymm hle hsub
      rw [heq]
      simp only [sub_zero]
      exact le_rfl

lemma match_right_RL_point (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) (hab2 : a.val + 2 ≤ b.val)
    {x y : Fin n} :
    weight ((G n).edist (R x) (L y)) - deltaRight a b (R x) (L y) ≤
      weight ((delR a b).edist (R x) (L y)) := by
  by_cases c1 : x = b ∧ y = a
  · rw [c1.1, c1.2]
    have hδ : deltaRight a b (R b) (L a) = 1/8 := by simp [deltaRight]
    rw [hδ]
    have hd : (G n).edist (R b) (L a) = 2 := by rw [edist_RL, if_neg (Ne.symm hab)]
    have hw : (delR a b).edist (R b) (L a) ≤ 3 := delR_walk3_cross2 hn hab
    calc weight ((G n).edist (R b) (L a)) - 1/8 = (1/8 : ℚ) := by
          rw [hd, weight_two]; norm_num
      _ = weight (3 : ℕ∞) := by rw [weight_three]
      _ ≤ weight ((delR a b).edist (R b) (L a)) := weight_anti hw
  · by_cases c2 : x = a ∧ y = b
    · rw [c2.1, c2.2]
      have hδ : deltaRight a b (R a) (L b) = 1/8 := by simp [deltaRight, hab, hab.symm]
      rw [hδ]
      have hd : (G n).edist (R a) (L b) = 2 := by rw [edist_RL, if_neg hab]
      have hw : (delR a b).edist (R a) (L b) ≤ 3 := delR_walk3_cross4 hn hab
      calc weight ((G n).edist (R a) (L b)) - 1/8 = (1/8 : ℚ) := by
            rw [hd, weight_two]; norm_num
        _ = weight (3 : ℕ∞) := by rw [weight_three]
        _ ≤ weight ((delR a b).edist (R a) (L b)) := weight_anti hw
    · have hδ : deltaRight a b (R x) (L y) = 0 := by simp [deltaRight, c1, c2]
      rw [hδ]
      have hle := delR_RL_le_old (a := a) (b := b) (x := x) (y := y)
        (fun h => c2 h) (fun h => c1 h)
      have hsub : (G n).edist (R x) (L y) ≤ (delR a b).edist (R x) (L y) :=
        edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
      have heq : (delR a b).edist (R x) (L y) = (G n).edist (R x) (L y) :=
        le_antisymm hle hsub
      rw [heq]
      simp only [sub_zero]
      exact le_rfl

lemma match_right_RR_point (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) (hab2 : a.val + 2 ≤ b.val)
    {x y : Fin n} (hxy : x ≠ y) :
    weight ((G n).edist (R x) (R y)) - deltaRight a b (R x) (R y) ≤
      weight ((delR a b).edist (R x) (R y)) := by
  have hnadj : ¬ AdjP a b := by unfold AdjP; omega
  by_cases c1 : x = a ∧ y = b
  · rw [c1.1, c1.2]
    have hδ : deltaRight a b (R a) (R b) = 1/4 := by simp [deltaRight, hab]
    rw [hδ]
    have hd : (G n).edist (R a) (R b) = 1 := by
      rw [edist_RR (show 5 ≤ n by omega), if_neg hab, if_neg hnadj]
    have hw : (delR a b).edist (R a) (R b) ≤ 2 := delR_walk2_RR hn hab hab2
    calc weight ((G n).edist (R a) (R b)) - 1/4 = (1/4 : ℚ) := by
          rw [hd, weight_one]; norm_num
      _ = weight (2 : ℕ∞) := by rw [weight_two]
      _ ≤ weight ((delR a b).edist (R a) (R b)) := weight_anti hw
  · by_cases c2 : x = b ∧ y = a
    · rw [c2.1, c2.2]
      have hδ : deltaRight a b (R b) (R a) = 1/4 := by simp [deltaRight, hab, hab.symm]
      rw [hδ]
      have hd : (G n).edist (R b) (R a) = 1 := by
        rw [edist_RR (show 5 ≤ n by omega), if_neg (Ne.symm hab), if_neg (by unfold AdjP; omega)]
      have hw : (delR a b).edist (R b) (R a) ≤ 2 := by
        rw [SimpleGraph.edist_comm]; exact delR_walk2_RR hn hab hab2
      calc weight ((G n).edist (R b) (R a)) - 1/4 = (1/4 : ℚ) := by
            rw [hd, weight_one]; norm_num
        _ = weight (2 : ℕ∞) := by rw [weight_two]
        _ ≤ weight ((delR a b).edist (R b) (R a)) := weight_anti hw
    · have hδ : deltaRight a b (R x) (R y) = 0 := by simp [deltaRight, c1, c2]
      rw [hδ]
      have hle := delR_RR_le_old hn hab (fun h => c1 h) (fun h => c2 h) hxy
      have hsub : (G n).edist (R x) (R y) ≤ (delR a b).edist (R x) (R y) :=
        edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _
      have heq : (delR a b).edist (R x) (R y) = (G n).edist (R x) (R y) :=
        le_antisymm hle hsub
      rw [heq]
      simp only [sub_zero]
      exact le_rfl

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

/-- `delM 0` distance from `L 0` to `R j`, `j ≥ 2`, is at least 3. -/
lemma delM0_L0_Rj_ge3 (hn : 5 ≤ n) {j : Fin n} (hj : 2 ≤ j.val) :
    3 ≤ (delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (R j) := by
  have h0v : ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 := rfl
  have h1v : ((⟨1, by omega⟩ : Fin n) : ℕ) = 1 := rfl
  have hgt : 2 < (delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (R j) := by
    rw [two_lt_edist_iff]
    refine ⟨by simp, ?_, ?_⟩
    · rw [delM_adj_LR]
      rintro ⟨h0, -⟩
      have hv := congrArg Fin.val h0
      rw [h0v] at hv
      omega
    · rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      rcases w with k | k
      · rw [delM_adj_LL] at h1
        rw [delM_adj_RL] at h2
        obtain ⟨hk, -⟩ := h2
        have hvk := congrArg Fin.val hk
        unfold AdjP at h1
        rw [h0v, ← hvk] at h1
        omega
      · rw [delM_adj_LR] at h1
        obtain ⟨h0, hne⟩ := h1
        exact hne ⟨rfl, h0.symm⟩
  rw [show (3:ℕ∞) = 2 + 1 by norm_num]
  exact Order.add_one_le_of_lt hgt

lemma delM0_R0_L1_ge3 (hn : 5 ≤ n) :
    3 ≤ (delM (⟨0, by omega⟩ : Fin n)).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨1, by omega⟩ : Fin n)) := by
  have h0v : ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 := rfl
  have h1v : ((⟨1, by omega⟩ : Fin n) : ℕ) = 1 := rfl
  have hgt : 2 < (delM (⟨0, by omega⟩ : Fin n)).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨1, by omega⟩ : Fin n)) := by
    rw [two_lt_edist_iff]
    refine ⟨by simp, ?_, ?_⟩
    · rw [delM_adj_RL]
      rintro ⟨h0, -⟩
      have hv := congrArg Fin.val h0
      rw [h0v, h1v] at hv
      exact Nat.zero_ne_one hv
    · rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      rcases w with k | k
      · rw [delM_adj_RL] at h1
        obtain ⟨h0, hne⟩ := h1
        exact hne ⟨rfl, h0.symm⟩
      · rw [delM_adj_RR] at h1
        rw [delM_adj_LR] at h2
        obtain ⟨hk1, -⟩ := h2
        obtain ⟨hk0, hna⟩ := h1
        rw [← hk1] at hna
        unfold AdjP at hna
        rw [h1v, h0v] at hna
        omega
  rw [show (3:ℕ∞) = 2 + 1 by norm_num]
  exact Order.add_one_le_of_lt hgt

lemma delM0_L0_Lj_ge4 (hn : 5 ≤ n) {j : Fin n} (hj : 4 ≤ j.val) :
    4 ≤ (delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (L j) := by
  have h0v : ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 := rfl
  have h1v : ((⟨1, by omega⟩ : Fin n) : ℕ) = 1 := rfl
  have hne : (L (⟨0, by omega⟩ : Fin n) : Fin n ⊕ Fin n) ≠ L j := by
    simp only [ne_eq, Sum.inl.injEq]
    intro h; have hv := congrArg Fin.val h; rw [h0v] at hv; omega
  have h1lt : 2 < (delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨1, by omega⟩ : Fin n)) (L j) := by
    rw [two_lt_edist_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have hv := congrArg Fin.val (Sum.inl.inj h); rw [h1v] at hv; omega
    · rw [delM_adj_LL]
      unfold AdjP
      rw [h1v]
      omega
    · rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      rcases w with k | k
      · rw [delM_adj_LL] at h1 h2
        rcases adjP_common (adjP_symm.1 h1) (adjP_symm.1 h2) with h | h | h
        · have hv := congrArg Fin.val h; rw [h1v] at hv; omega
        · unfold AdjP at h; rw [h1v] at h; omega
        · unfold TwoP at h; rw [h1v] at h; omega
      · rw [delM_adj_LR] at h1 h2
        obtain ⟨hk1, -⟩ := h1
        obtain ⟨hkj, -⟩ := h2
        have hv1 := congrArg Fin.val hk1
        have hvj := congrArg Fin.val hkj
        rw [h1v] at hv1
        omega
  have hgt : 3 < (delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (L j) := by
    apply three_lt_edist hne
    intro w hw
    rcases w with k | k
    · rw [delM_adj_LL] at hw
      have hvk : k.val = 1 := by unfold AdjP at hw; rw [h0v] at hw; omega
      have hk : k = (⟨1, by omega⟩ : Fin n) := by ext; omega
      rw [hk]
      exact h1lt
    · rw [delM_adj_LR] at hw
      obtain ⟨h0, hne'⟩ := hw
      exfalso
      exact hne' ⟨rfl, h0.symm⟩
  rw [show (4:ℕ∞) = 3 + 1 by norm_num]
  exact Order.add_one_le_of_lt hgt

lemma delM0_L0_R0_ge4 (hn : 5 ≤ n) :
    4 ≤ (delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n)) := by
  have h0v : ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 := rfl
  have h1v : ((⟨1, by omega⟩ : Fin n) : ℕ) = 1 := rfl
  have hne : (L (⟨0, by omega⟩ : Fin n) : Fin n ⊕ Fin n) ≠ R (⟨0, by omega⟩ : Fin n) := by simp
  have h1lt : 2 < (delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨1, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n)) := by
    have h := delM0_R0_L1_ge3 hn
    rw [SimpleGraph.edist_comm] at h
    exact lt_of_lt_of_le (by norm_num) h
  have hgt : 3 < (delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n)) := by
    apply three_lt_edist hne
    intro w hw
    rcases w with k | k
    · rw [delM_adj_LL] at hw
      have hvk : k.val = 1 := by unfold AdjP at hw; rw [h0v] at hw; omega
      have hk : k = (⟨1, by omega⟩ : Fin n) := by ext; omega
      rw [hk]
      exact h1lt
    · rw [delM_adj_LR] at hw
      obtain ⟨h0, hne'⟩ := hw
      exfalso
      exact hne' ⟨rfl, h0.symm⟩
  rw [show (4:ℕ∞) = 3 + 1 by norm_num]
  exact Order.add_one_le_of_lt hgt

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma closeness_delete_ge (e : Sym2 (Fin n ⊕ Fin n)) (δ : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ)
    (T : ℚ)
    (hpoint : ∀ u v, u ≠ v →
      weight ((G n).edist u v) - δ u v ≤ weight (((G n).deleteEdges {e}).edist u v))
    (hsum : ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δ u v ≤ T) :
    closeness (G n) - T ≤ closeness ((G n).deleteEdges {e}) := by
  have hA : (∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
      (weight ((G n).edist u v) - δ u v)) =
      closeness (G n) - ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δ u v := by
    simp only [closeness, Finset.sum_sub_distrib]
  have hle : (∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
      (weight ((G n).edist u v) - δ u v)) ≤
      closeness ((G n).deleteEdges {e}) := by
    simp only [closeness]
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v hv
    exact hpoint u v (fun h => (Finset.mem_erase.1 hv).1 h.symm)
  calc closeness (G n) - T ≤ closeness (G n) -
        ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δ u v := by linarith
    _ = (∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
        (weight ((G n).edist u v) - δ u v)) := hA.symm
    _ ≤ closeness ((G n).deleteEdges {e}) := hle

lemma closeness_delete_le (e : Sym2 (Fin n ⊕ Fin n)) (δ : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℚ)
    (T : ℚ)
    (hpoint : ∀ u v, u ≠ v →
      weight (((G n).deleteEdges {e}).edist u v) ≤ weight ((G n).edist u v) - δ u v)
    (hsum : ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u, δ u v = T) :
    closeness ((G n).deleteEdges {e}) ≤ closeness (G n) - T := by
  have hle : closeness ((G n).deleteEdges {e}) ≤
      ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
        (weight ((G n).edist u v) - δ u v) := by
    simp only [closeness]
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v hv
    exact hpoint u v (fun h => (Finset.mem_erase.1 hv).1 h.symm)
  have hA : (∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
      (weight ((G n).edist u v) - δ u v)) =
      closeness (G n) - T := by
    simp only [closeness, Finset.sum_sub_distrib, hsum]
  exact hle.trans_eq hA

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
lemma match_zero_upper (hn : 5 ≤ n) {u v : Fin n ⊕ Fin n} (huv : u ≠ v) :
    weight ((delM (⟨0, by omega⟩ : Fin n)).edist u v) ≤
      weight ((G n).edist u v) - deltaMatch (⟨0, by omega⟩ : Fin n) u v := by
  have h0v : ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 := rfl
  have h1v : ((⟨1, by omega⟩ : Fin n) : ℕ) = 1 := rfl
  have hmono : ∀ {x y : Fin n ⊕ Fin n}, weight ((delM (⟨0, by omega⟩ : Fin n)).edist x y) ≤
      weight ((G n).edist x y) := by
    intro x y
    exact weight_anti (edist_le_of_le (SimpleGraph.deleteEdges_le _) _ _)
  rcases u with x | x <;> rcases v with y | y
  · simp only [deltaMatch]
    by_cases c1 : (x = ⟨0, by omega⟩ ∧ Far (⟨0, by omega⟩ : Fin n) y) ∨
                  (y = ⟨0, by omega⟩ ∧ Far (⟨0, by omega⟩ : Fin n) x)
    · rw [if_pos c1]
      rcases c1 with ⟨hx, hfar⟩ | ⟨hy, hfar⟩
      · have hy4 : 4 ≤ y.val := by unfold Far at hfar; omega
        rw [hx]
        have hne : (⟨0, by omega⟩ : Fin n) ≠ y := by intro h; have hv := congrArg Fin.val h; rw [h0v] at hv; omega
        have hd : (G n).edist (L (⟨0, by omega⟩ : Fin n)) (L y) = 3 := by
          rw [edist_LL, if_neg hne, if_neg (by unfold AdjP; rw [h0v]; omega),
            if_neg (by unfold TwoP; rw [h0v]; omega)]
        have hlow := delM0_L0_Lj_ge4 hn hy4
        calc weight ((delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (L y))
            ≤ weight (4 : ℕ∞) := weight_anti hlow
          _ = weight ((G n).edist (L (⟨0, by omega⟩ : Fin n)) (L y)) - 1/16 := by
              rw [hd, weight_three, weight_four]; norm_num
      · have hx4 : 4 ≤ x.val := by unfold Far at hfar; omega
        rw [hy]
        have hne : x ≠ (⟨0, by omega⟩ : Fin n) := by intro h; have hv := congrArg Fin.val h; rw [h0v] at hv; omega
        have hd : (G n).edist (L x) (L (⟨0, by omega⟩ : Fin n)) = 3 := by
          rw [SimpleGraph.edist_comm]
          rw [edist_LL, if_neg (Ne.symm hne), if_neg (by unfold AdjP; rw [h0v]; omega),
            if_neg (by unfold TwoP; rw [h0v]; omega)]
        have hlow := delM0_L0_Lj_ge4 hn hx4
        have hlow' : weight ((delM (⟨0, by omega⟩ : Fin n)).edist
            (L x) (L (⟨0, by omega⟩ : Fin n))) ≤ weight (4 : ℕ∞) := by
          rw [SimpleGraph.edist_comm]
          exact weight_anti hlow
        calc weight ((delM (⟨0, by omega⟩ : Fin n)).edist (L x) (L (⟨0, by omega⟩ : Fin n)))
            ≤ weight (4 : ℕ∞) := hlow'
          _ = weight ((G n).edist (L x) (L (⟨0, by omega⟩ : Fin n))) - 1/16 := by
              rw [hd, weight_three, weight_four]; norm_num
    · rw [if_neg c1]
      simpa [sub_zero] using hmono (x := L x) (y := L y)
  · simp only [deltaMatch]
    by_cases c1 : x = ⟨0, by omega⟩ ∧ y = ⟨0, by omega⟩
    · rw [if_pos c1]
      obtain ⟨hx, hy⟩ := c1
      rw [hx, hy]
      have hd : (G n).edist (L (⟨0, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n)) = 1 := by
        rw [edist_LR, if_pos rfl]
      have hlow := delM0_L0_R0_ge4 hn
      calc weight ((delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n)))
          ≤ weight (4 : ℕ∞) := weight_anti hlow
        _ = weight ((G n).edist (L (⟨0, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n))) - 7/16 := by
            rw [hd, weight_one, weight_four]; norm_num
    · rw [if_neg c1]
      by_cases c2 : x = ⟨0, by omega⟩ ∧ y ≠ ⟨0, by omega⟩ ∧ ¬ AdjP (⟨0, by omega⟩ : Fin n) y
      · rw [if_pos c2]
        obtain ⟨hx, hy0, hna⟩ := c2
        have hy2 : 2 ≤ y.val := by
          unfold AdjP at hna
          rw [h0v] at hna
          omega
        rw [hx]
        have hne : (⟨0, by omega⟩ : Fin n) ≠ y := by intro h; exact hy0 h.symm
        have hd : (G n).edist (L (⟨0, by omega⟩ : Fin n)) (R y) = 2 := by
          rw [edist_LR, if_neg hne]
        have hlow := delM0_L0_Rj_ge3 hn hy2
        calc weight ((delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨0, by omega⟩ : Fin n)) (R y))
            ≤ weight (3 : ℕ∞) := weight_anti hlow
          _ = weight ((G n).edist (L (⟨0, by omega⟩ : Fin n)) (R y)) - 1/8 := by
              rw [hd, weight_two, weight_three]; norm_num
      · rw [if_neg c2]
        by_cases c3 : y = ⟨0, by omega⟩ ∧ AdjP x (⟨0, by omega⟩ : Fin n)
        · rw [if_pos c3]
          obtain ⟨hy, hadj⟩ := c3
          have hx1 : x = (⟨1, by omega⟩ : Fin n) := by
            unfold AdjP at hadj
            rw [h0v] at hadj
            ext
            omega
          rw [hy, hx1]
          have hd : (G n).edist (L (⟨1, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n)) = 2 := by
            rw [edist_LR, if_neg (fun h => by
              have hv := congrArg Fin.val h
              rw [h1v, h0v] at hv
              omega)]
          have hlow0 := delM0_R0_L1_ge3 hn
          have hlow : weight ((delM (⟨0, by omega⟩ : Fin n)).edist
              (L (⟨1, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n))) ≤ weight (3 : ℕ∞) := by
            have h := hlow0
            rw [SimpleGraph.edist_comm] at h
            exact weight_anti h
          calc weight ((delM (⟨0, by omega⟩ : Fin n)).edist (L (⟨1, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n)))
              ≤ weight (3 : ℕ∞) := hlow
            _ = weight ((G n).edist (L (⟨1, by omega⟩ : Fin n)) (R (⟨0, by omega⟩ : Fin n))) - 1/8 := by
                rw [hd, weight_two, weight_three]; norm_num
        · rw [if_neg c3]
          simpa [sub_zero] using hmono (x := L x) (y := R y)
  · simp only [deltaMatch]
    by_cases c1 : x = ⟨0, by omega⟩ ∧ y = ⟨0, by omega⟩
    · rw [if_pos c1]
      obtain ⟨hx, hy⟩ := c1
      rw [hx, hy]
      have hd : (G n).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨0, by omega⟩ : Fin n)) = 1 := by
        rw [edist_RL, if_pos rfl]
      have hlow0 := delM0_L0_R0_ge4 hn
      have hlow : weight ((delM (⟨0, by omega⟩ : Fin n)).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨0, by omega⟩ : Fin n))) ≤ weight (4 : ℕ∞) := by
        have h := hlow0
        rw [SimpleGraph.edist_comm] at h
        exact weight_anti h
      calc weight ((delM (⟨0, by omega⟩ : Fin n)).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨0, by omega⟩ : Fin n)))
          ≤ weight (4 : ℕ∞) := hlow
        _ = weight ((G n).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨0, by omega⟩ : Fin n))) - 7/16 := by
            rw [hd, weight_one, weight_four]; norm_num
    · rw [if_neg c1]
      by_cases c2 : x = ⟨0, by omega⟩ ∧ AdjP (⟨0, by omega⟩ : Fin n) y
      · rw [if_pos c2]
        obtain ⟨hx, hadj⟩ := c2
        have hy1 : y = (⟨1, by omega⟩ : Fin n) := by
          unfold AdjP at hadj
          rw [h0v] at hadj
          ext
          omega
        rw [hx, hy1]
        have hd : (G n).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨1, by omega⟩ : Fin n)) = 2 := by
          rw [edist_RL, if_neg (fun h => by
            have hv := congrArg Fin.val h
            rw [h0v, h1v] at hv
            omega)]
        have hlow := delM0_R0_L1_ge3 hn
        calc weight ((delM (⟨0, by omega⟩ : Fin n)).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨1, by omega⟩ : Fin n)))
            ≤ weight (3 : ℕ∞) := weight_anti hlow
          _ = weight ((G n).edist (R (⟨0, by omega⟩ : Fin n)) (L (⟨1, by omega⟩ : Fin n))) - 1/8 := by
              rw [hd, weight_two, weight_three]; norm_num
      · rw [if_neg c2]
        by_cases c3 : y = ⟨0, by omega⟩ ∧ ¬ AdjP (⟨0, by omega⟩ : Fin n) x
        · rw [if_pos c3]
          obtain ⟨hy, hna⟩ := c3
          have hx2 : 2 ≤ x.val := by
            unfold AdjP at hna
            rw [h0v] at hna
            omega
          rw [hy]
          have hd : (G n).edist (R x) (L (⟨0, by omega⟩ : Fin n)) = 2 := by
            rw [edist_RL, if_neg (fun h => by
              have hv := congrArg Fin.val h
              rw [h0v] at hv
              omega)]
          have hlow0 := delM0_L0_Rj_ge3 hn hx2
          have hlow : weight ((delM (⟨0, by omega⟩ : Fin n)).edist
              (R x) (L (⟨0, by omega⟩ : Fin n))) ≤ weight (3 : ℕ∞) := by
            have h := hlow0
            rw [SimpleGraph.edist_comm] at h
            exact weight_anti h
          calc weight ((delM (⟨0, by omega⟩ : Fin n)).edist (R x) (L (⟨0, by omega⟩ : Fin n)))
              ≤ weight (3 : ℕ∞) := hlow
            _ = weight ((G n).edist (R x) (L (⟨0, by omega⟩ : Fin n))) - 1/8 := by
                rw [hd, weight_two, weight_three]; norm_num
        · rw [if_neg c3]
          simpa [sub_zero] using hmono (x := R x) (y := L y)
  · simp only [deltaMatch]
    simpa [sub_zero] using hmono (x := R x) (y := R y)

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

set_option maxHeartbeats 4000000 in
theorem thm_generic (n : ℕ) (hn : 7 ≤ n) :
    residual (compPrism (pathGraph n)) =
      (((9 * (n : ℚ) ^ 2 - 7) / 8 : ℚ) : WithTop ℚ) := by
  have hC := thm9 n (by omega)
  have htarget : (3 * (n : ℚ) + 1) / 8 ≤ (9 * (n : ℚ) ^ 2 - 7) / 8 := by
    nlinarith [show (7:ℚ) ≤ n by exact_mod_cast hn]
  have hval : (9 * (n : ℚ) ^ 2 + 3 * n - 6) / 8 - (3 * (n : ℚ) + 1) / 8 =
      (9 * (n : ℚ) ^ 2 - 7) / 8 := by ring
  have hnq : (7 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h15 : (15/8 : ℚ) ≤ (3 * (n : ℚ) + 1) / 8 := by nlinarith
  have h98 : (9/8 : ℚ) ≤ (3 * (n : ℚ) + 1) / 8 := by nlinarith
  rw [residual]
  refine le_antisymm ?_ ?_
  · -- inf ≤ value
    let z : Fin n := ⟨0, by omega⟩
    have hmem : s(L z, R z) ∈ (G n).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact adj_LR.2 rfl
    have hle := Finset.inf_le (s := (G n).edgeFinset)
      (f := fun e => ((closeness ((G n).deleteEdges {e}) : ℚ) : WithTop ℚ)) hmem
    refine hle.trans ?_
    change ((closeness ((G n).deleteEdges {s(L z, R z)}) : ℚ) : WithTop ℚ) ≤
      (((9 * (n : ℚ) ^ 2 - 7) / 8 : ℚ) : WithTop ℚ)
    have hup : closeness ((G n).deleteEdges {s(L z, R z)}) ≤
        closeness (G n) - (3 * (n : ℚ) + 1) / 8 := by
      have hge := closeness_delete_le (n := n) (e := s(L z, R z))
        (deltaMatch z) ((3 * (n : ℚ) + 1) / 8)
        (fun u v huv => match_zero_upper (by omega) (u := u) (v := v) huv)
        (by simpa [z] using sum_deltaMatch_zero (n := n) (by omega))
      simpa using hge
    rw [WithTop.coe_le_coe]
    rw [hC] at hup
    rw [hval] at hup
    exact hup
  · -- value ≤ inf
    apply Finset.le_inf
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rcases u with a | a <;> rcases v with b | b
      · -- left path edge
        rw [adj_LL] at he
        rcases he with hab1 | hab1
        · have hpt : ∀ u v : Fin n ⊕ Fin n, u ≠ v →
              weight ((G n).edist u v) - deltaLeft a b u v ≤
                weight (((G n).deleteEdges {s(L a, L b)}).edist u v) := by
            intro u v huv
            rcases u with x | x <;> rcases v with y | y
            · exact match_left_point (by omega) hab1 (fun h => huv (congrArg Sum.inl h))
            · exact match_left_LR_point (by omega) hab1
            · exact match_left_RL_point (by omega) hab1
            · exact match_left_RR_point (by omega) (fun h => huv (congrArg Sum.inr h))
          have hd := closeness_delete_ge (n := n) (e := s(L a, L b)) (deltaLeft a b) (15/8) hpt
            (by simpa [delL] using sum_deltaLeft (by omega) hab1)
          have hd' : closeness (G n) - (3 * (n : ℚ) + 1) / 8 ≤
              closeness ((G n).deleteEdges {s(L a, L b)}) := by linarith [h15]
          rw [WithTop.coe_le_coe]
          have hv : (9 * (n : ℚ) ^ 2 - 7) / 8 = closeness (G n) - (3 * (n : ℚ) + 1) / 8 := by
            rw [hC]; linarith [hval]
          rw [hv]
          exact hd'
        · rw [show s(L a, L b) = s(L b, L a) from Sym2.eq_swap]
          have hpt : ∀ u v : Fin n ⊕ Fin n, u ≠ v →
              weight ((G n).edist u v) - deltaLeft b a u v ≤
                weight (((G n).deleteEdges {s(L b, L a)}).edist u v) := by
            intro u v huv
            rcases u with x | x <;> rcases v with y | y
            · exact match_left_point (by omega) hab1 (fun h => huv (congrArg Sum.inl h))
            · exact match_left_LR_point (by omega) hab1
            · exact match_left_RL_point (by omega) hab1
            · exact match_left_RR_point (by omega) (fun h => huv (congrArg Sum.inr h))
          have hd := closeness_delete_ge (n := n) (e := s(L b, L a)) (deltaLeft b a) (15/8) hpt
            (by simpa [delL] using sum_deltaLeft (by omega) hab1)
          have hd' : closeness (G n) - (3 * (n : ℚ) + 1) / 8 ≤
              closeness ((G n).deleteEdges {s(L b, L a)}) := by linarith [h15]
          rw [WithTop.coe_le_coe]
          have hv : (9 * (n : ℚ) ^ 2 - 7) / 8 = closeness (G n) - (3 * (n : ℚ) + 1) / 8 := by
            rw [hC]; linarith [hval]
          rw [hv]
          exact hd'
      · -- matching L-R
        rw [adj_LR] at he
        subst he
        have hpt : ∀ u v : Fin n ⊕ Fin n, u ≠ v →
            weight ((G n).edist u v) - deltaMatch a u v ≤
              weight (((G n).deleteEdges {s(L a, R a)}).edist u v) := by
          intro u v huv
          rcases u with x | x <;> rcases v with y | y
          · exact match_LL_point (fun h => huv (congrArg Sum.inl h))
          · exact match_LR_point (by omega)
          · exact match_RL_point (by omega)
          · exact match_RR_point (by omega) (fun h => huv (congrArg Sum.inr h))
        have hd := closeness_delete_ge (n := n) (e := s(L a, R a)) (deltaMatch a)
          ((3 * (n : ℚ) + 1) / 8) hpt (by simpa [delM] using sum_deltaMatch_le (by omega) a)
        rw [WithTop.coe_le_coe]
        have hv : (9 * (n : ℚ) ^ 2 - 7) / 8 = closeness (G n) - (3 * (n : ℚ) + 1) / 8 := by
          rw [hC]; linarith [hval]
        rw [hv]
        exact hd
      · -- matching R-L
        rw [adj_RL] at he
        subst he
        rw [show s(R a, L a) = s(L a, R a) from Sym2.eq_swap]
        have hpt : ∀ u v : Fin n ⊕ Fin n, u ≠ v →
            weight ((G n).edist u v) - deltaMatch a u v ≤
              weight (((G n).deleteEdges {s(L a, R a)}).edist u v) := by
          intro u v huv
          rcases u with x | x <;> rcases v with y | y
          · exact match_LL_point (fun h => huv (congrArg Sum.inl h))
          · exact match_LR_point (by omega)
          · exact match_RL_point (by omega)
          · exact match_RR_point (by omega) (fun h => huv (congrArg Sum.inr h))
        have hd := closeness_delete_ge (n := n) (e := s(L a, R a)) (deltaMatch a)
          ((3 * (n : ℚ) + 1) / 8) hpt (by simpa [delM] using sum_deltaMatch_le (by omega) a)
        rw [WithTop.coe_le_coe]
        have hv : (9 * (n : ℚ) ^ 2 - 7) / 8 = closeness (G n) - (3 * (n : ℚ) + 1) / 8 := by
          rw [hC]; linarith [hval]
        rw [hv]
        exact hd
      · -- right complement edge
        rw [adj_RR] at he
        obtain ⟨hab, hnadj⟩ := he
        have hcases : a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val := by
          unfold AdjP at hnadj; omega
        rcases hcases with hab2 | hba2
        · have hpt : ∀ u v : Fin n ⊕ Fin n, u ≠ v →
              weight ((G n).edist u v) - deltaRight a b u v ≤
                weight (((G n).deleteEdges {s(R a, R b)}).edist u v) := by
            intro u v huv
            rcases u with x | x <;> rcases v with y | y
            · exact match_right_LL_point (by omega) hab hab2 (fun h => huv (congrArg Sum.inl h))
            · exact match_right_LR_point (by omega) hab hab2
            · exact match_right_RL_point (by omega) hab hab2
            · exact match_right_RR_point (by omega) hab hab2 (fun h => huv (congrArg Sum.inr h))
          have hd := closeness_delete_ge (n := n) (e := s(R a, R b)) (deltaRight a b) (9/8) hpt
            (by simpa [delR] using sum_deltaRight (n := n) (a := a) (b := b) hab)
          have hd' : closeness (G n) - (3 * (n : ℚ) + 1) / 8 ≤
              closeness ((G n).deleteEdges {s(R a, R b)}) := by linarith [h98]
          rw [WithTop.coe_le_coe]
          have hv : (9 * (n : ℚ) ^ 2 - 7) / 8 = closeness (G n) - (3 * (n : ℚ) + 1) / 8 := by
            rw [hC]; linarith [hval]
          rw [hv]
          exact hd'
        · rw [show s(R a, R b) = s(R b, R a) from Sym2.eq_swap]
          have hpt : ∀ u v : Fin n ⊕ Fin n, u ≠ v →
              weight ((G n).edist u v) - deltaRight b a u v ≤
                weight (((G n).deleteEdges {s(R b, R a)}).edist u v) := by
            intro u v huv
            rcases u with x | x <;> rcases v with y | y
            · exact match_right_LL_point (by omega) (Ne.symm hab) hba2 (fun h => huv (congrArg Sum.inl h))
            · exact match_right_LR_point (by omega) (Ne.symm hab) hba2
            · exact match_right_RL_point (by omega) (Ne.symm hab) hba2
            · exact match_right_RR_point (by omega) (Ne.symm hab) hba2 (fun h => huv (congrArg Sum.inr h))
          have hd := closeness_delete_ge (n := n) (e := s(R b, R a)) (deltaRight b a) (9/8) hpt
            (by simpa [delR] using sum_deltaRight (n := n) (a := b) (b := a) (Ne.symm hab))
          have hd' : closeness (G n) - (3 * (n : ℚ) + 1) / 8 ≤
              closeness ((G n).deleteEdges {s(R b, R a)}) := by linarith [h98]
          rw [WithTop.coe_le_coe]
          have hv : (9 * (n : ℚ) ^ 2 - 7) / 8 = closeness (G n) - (3 * (n : ℚ) + 1) / 8 := by
            rw [hC]; linarith [hval]
          rw [hv]
          exact hd'

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph

def Dk {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    ℕ → W → W → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => Dk H k u v || decide (∃ w, Dk H k u w = true ∧ H.Adj w v)

theorem Dk_iff {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (k : ℕ) (u v : W) : Dk H k u v = true ↔ H.edist u v ≤ k := by
  induction k generalizing v with
  | zero => simp [Dk, edist_eq_zero_iff]
  | succ k ih =>
    simp only [Dk, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨w, hw, hadj⟩)
      · exact h.trans (by norm_cast; omega)
      · calc H.edist u v ≤ H.edist u w + H.edist w v := H.edist_triangle
          _ ≤ k + 1 := add_le_add hw (edist_eq_one_iff_adj.2 hadj).le
    · intro h
      by_cases h' : H.edist u v ≤ k
      · exact Or.inl h'
      · right
        have hne : H.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
        have e : H.edist u v = ((k + 1 : ℕ) : ℕ∞) :=
          le_antisymm h (by push_cast; exact Order.add_one_le_of_lt (not_le.1 h'))
        have hlen : p.length = k + 1 := by exact_mod_cast hp.trans e
        have hnil : ¬ p.Nil := by simp [← Walk.length_eq_zero_iff, hlen]
        refine ⟨p.penultimate, ?_, p.adj_penultimate hnil⟩
        have := edist_le p.dropLast
        simp [hlen] at this
        exact this

def scan {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (u v : W) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, k => if Dk H k u v then (1 / 2 : ℚ) ^ k else scan H u v n (k + 1)

def Cl {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] : ℚ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, scan H i j (Fintype.card W) 0

theorem Cl_eq {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    closeness H = Cl H := by
  unfold closeness Cl
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have key : ∀ n k : ℕ, (∀ j < k, ¬ H.edist u v ≤ j) →
      (H.edist u v = ⊤ ∨ H.edist u v < ((k + n : ℕ) : ℕ∞)) →
      weight (H.edist u v) = scan H u v n k := by
    intro n
    induction n with
    | zero =>
      intro k hk h
      rcases h with h | h
      · simp [weight, h, scan]
      · exfalso
        cases k with
        | zero => simp at h
        | succ j =>
          refine hk j (Nat.lt_succ_self j) ((ENat.lt_add_one_iff (ENat.natCast_ne_top j)).1 ?_)
          simpa using h
    | succ n ih =>
      intro k hk h
      by_cases hD : Dk H k u v = true
      · have h1 := (Dk_iff H k u v).1 hD
        have : H.edist u v = k := by
          refine le_antisymm h1 ?_
          cases k with
          | zero => simp
          | succ j =>
            push_cast
            exact Order.add_one_le_of_lt (not_le.1 (hk j (Nat.lt_succ_self j)))
        simp [scan, hD, weight, this]
      · simp only [scan, hD]
        refine ih (k + 1) (fun j hj => ?_) (by rwa [show k + 1 + n = k + (n + 1) by omega])
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hk j hj
        · exact fun h' => hD ((Dk_iff H _ u v).2 h')
  refine key _ 0 (by simp) ?_
  by_cases hne : H.edist u v = ⊤
  · exact Or.inl hne
  · right
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    calc H.edist u v ≤ p.bypass.length := edist_le _
      _ < ((0 + Fintype.card W : ℕ) : ℕ∞) := by
        exact_mod_cast (by simpa using p.bypass_isPath.length_lt)

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem residual_path5 :
    residual (compPrism (pathGraph 5)) = ((109/4 : ℚ) : WithTop ℚ) :=
  Dangalchev2026.path_prism_residual_5

open Dangalchev2026 SimpleGraph in
theorem residual_path6 :
    residual (compPrism (pathGraph 6)) = ((317/8 : ℚ) : WithTop ℚ) :=
  Dangalchev2026.path_prism_residual_6

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) (hn : 5 ≤ n) :
    residual (compPrism (pathGraph n)) =
      (((9 * (n : ℚ) ^ 2 - 7) / 8 : ℚ) : WithTop ℚ) := by
  by_cases h5 : n = 5
  · subst h5
    rw [residual_path5]
    norm_num
  by_cases h6 : n = 6
  · subst h6
    rw [residual_path6]
    norm_num
  · exact Dangalchev2026.thm_generic n (by omega)
