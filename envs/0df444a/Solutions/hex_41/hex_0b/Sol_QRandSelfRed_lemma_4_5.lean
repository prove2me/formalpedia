-- Prove2me | solution 1 for QRandSelfRed.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:16:02.043366+00:00
-- url     : https://prove2.me/submissions/94291c47-be73-49b5-976c-621c849546ab

import Definitions.hex_b5.hex_39.Def_QRandSelfRed_Tree

open Matrix
open QRandSelfRed

namespace P2M_410b75f3

section SelectLemmas

variable {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n : ℕ}

lemma rowVal_eq (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) (r : Fin n) :
    rowVal M v r = (M *ᵥ v) r := by
  unfold rowVal supp
  rw [Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j = 0
  · simp [h]
  · simp [h]

lemma firstDiff_none {y y' : Fin n → 𝔽} (h : firstDiff y y' = none) : y = y' := by
  unfold firstDiff at h
  rw [List.find?_eq_none] at h
  funext r
  have := h r (List.mem_finRange r)
  simpa using this

lemma firstDiff_some {y y' : Fin n → 𝔽} {r : Fin n} (h : firstDiff y y' = some r) :
    y r ≠ y' r := by
  unfold firstDiff at h
  have := List.find?_some h
  simpa using this

lemma selectStep_left (M : Matrix (Fin n) (Fin n) 𝔽) (v y : Fin n → 𝔽) :
    selectStep M v (M *ᵥ v) y = M *ᵥ v := by
  unfold selectStep
  split
  · rfl
  · rename_i r _
    rw [rowVal_eq]
    simp

lemma selectStep_right (M : Matrix (Fin n) (Fin n) 𝔽) (v ystar : Fin n → 𝔽) :
    selectStep M v ystar (M *ᵥ v) = M *ᵥ v := by
  unfold selectStep
  split
  · rename_i h
    exact (firstDiff_none h).symm
  · rename_i r h
    have hr := firstDiff_some h
    rw [rowVal_eq]
    rw [if_neg (fun h' => hr h'.symm)]

lemma foldl_select (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) :
    ∀ (ys : List (Fin n → 𝔽)) (y : Fin n → 𝔽), (y = M *ᵥ v ∨ M *ᵥ v ∈ ys) →
      ys.foldl (selectStep M v) y = M *ᵥ v := by
  intro ys
  induction ys with
  | nil =>
    intro y h
    rcases h with h | h
    · simpa using h
    · simp at h
  | cons z zs ih =>
    intro y h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · left
      rw [h, selectStep_left]
    · rcases List.mem_cons.1 h with h' | h'
      · left
        rw [← h', selectStep_right]
      · right
        exact h'

lemma select_eq_of_mem (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽)
    (l : List (Fin n → 𝔽)) (h : M *ᵥ v ∈ l) : select M v l = M *ᵥ v := by
  cases l with
  | nil => simp at h
  | cons y ys =>
    unfold select
    apply foldl_select
    rcases List.mem_cons.1 h with h' | h'
    · left; exact h'.symm
    · right; exact h'

lemma WG_append (V : Submodule 𝔽 (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽)))
    (p : (Fin n → 𝔽) × (Fin n → 𝔽)) :
    WG V (G ++ [p]) = WG V G ⊔ Submodule.span 𝔽 {p.1} := by
  unfold WG
  rw [sup_assoc, ← Submodule.span_union]
  congr 2
  ext g
  simp only [List.mem_append, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh | hh⟩
    · exact Or.inl ⟨h, hh⟩
    · right
      rw [← hh]
  · rintro (⟨h, hh⟩ | hh)
    · exact ⟨h, Or.inl hh⟩
    · exact ⟨p.2, Or.inr (by rw [hh])⟩

lemma finrank_WG_append (V : Submodule 𝔽 (Fin n → 𝔽))
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽)))
    (p : (Fin n → 𝔽) × (Fin n → 𝔽)) (hp : p.1 ∉ WG V G) :
    Module.finrank 𝔽 (WG V (G ++ [p])) = Module.finrank 𝔽 (WG V G) + 1 := by
  rw [WG_append]
  have hne : p.1 ≠ 0 := fun h => hp (h ▸ Submodule.zero_mem _)
  have hdisj : Disjoint (WG V G) (Submodule.span 𝔽 {p.1}) :=
    Submodule.disjoint_span_singleton_of_notMem hp
  have := Submodule.finrank_sup_add_finrank_inf_eq (WG V G) (Submodule.span 𝔽 {p.1})
  rw [hdisj.eq_bot, finrank_span_singleton hne] at this
  simp only [finrank_bot, add_zero] at this
  omega

lemma wt_leaf_le (x : Fin n → 𝔽) (b : ℕ) {h : ℕ} (u : Node h) (hu : u.IsLeaf) :
    wt (nodeVec x b u) ≤ b := by
  unfold wt supp
  have hsub : (Finset.univ.filter (fun j => nodeVec x b u j ≠ 0)).map Fin.valEmbedding ⊆
      Finset.Ico (u.lo b) (u.hi b) := by
    intro j hj
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hj
    obtain ⟨j', hj', rfl⟩ := hj
    simp only [nodeVec] at hj'
    split_ifs at hj' with hc
    · exact Finset.mem_Ico.2 hc
    · exact absurd rfl hj'
  have := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Ico] at this
  have hlohi : u.hi b - u.lo b = b := by
    unfold Node.IsLeaf at hu
    simp only [Node.hi, Node.lo, hu, Nat.sub_self, pow_zero, mul_one]
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  omega

end SelectLemmas

/-- The two children split the coordinate interval of an internal node. -/
lemma nodeVec_child_add {𝔽 : Type} [Field 𝔽] {n : ℕ} (x : Fin n → 𝔽) (b : ℕ) {h : ℕ}
    (u : Node h) (hu : (u.1 : ℕ) < h) :
    nodeVec x b u = nodeVec x b (u.child hu false) + nodeVec x b (u.child hu true) := by
  obtain ⟨e, he⟩ : ∃ e, h - (u.1 : ℕ) = e + 1 := ⟨h - ((u.1 : ℕ) + 1), by omega⟩
  have he' : h - ((u.1 : ℕ) + 1) = e := by omega
  have e1 : (u.child hu false).lo b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) := by
    simp only [Node.lo, Node.child, Fin.val_mk, Bool.toNat_false, add_zero, he']
    ring
  have e2 : (u.child hu false).hi b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) + 2 ^ e * b := by
    simp only [Node.hi, Node.child, Fin.val_mk, Bool.toNat_false, add_zero, he']
    ring
  have e3 : (u.child hu true).lo b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) + 2 ^ e * b := by
    simp only [Node.lo, Node.child, Fin.val_mk, Bool.toNat_true, he']
    ring
  have e4 : (u.child hu true).hi b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) + 2 * (2 ^ e * b) := by
    simp only [Node.hi, Node.child, Fin.val_mk, Bool.toNat_true, he']
    ring
  have e5 : u.lo b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) := by
    simp only [Node.lo, he]
    ring
  have e6 : u.hi b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) + 2 * (2 ^ e * b) := by
    simp only [Node.hi, he]
    ring
  funext j
  simp only [nodeVec, Pi.add_apply, e1, e2, e3, e4, e5, e6]
  generalize (u.2 : ℕ) * (2 ^ e * b) = P
  generalize 2 ^ e * b = m
  split_ifs <;> first | (exfalso; omega) | simp

/-- A child is a proper descendant. -/
lemma child_isProperDesc {h : ℕ} (u : Node h) (hu : (u.1 : ℕ) < h) (c : Bool) :
    (u.child hu c).IsProperDesc u := by
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  refine ⟨?_, ?_⟩
  · simp [Node.child]
  · simp only [Node.child, Fin.val_mk]
    rw [show (u.1 : ℕ) + 1 - (u.1 : ℕ) = 1 by omega, pow_one]
    omega

/-- A proper descendant of a child is a proper descendant. -/
lemma isProperDesc_of_child {h : ℕ} (u : Node h) (hu : (u.1 : ℕ) < h) (c : Bool)
    (u' : Node h) (hd : u'.IsProperDesc (u.child hu c)) : u'.IsProperDesc u := by
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  obtain ⟨h1, h2⟩ := hd
  simp only [Node.child, Fin.val_mk] at h1 h2
  refine ⟨by omega, ?_⟩
  have : (u'.1 : ℕ) - (u.1 : ℕ) = ((u'.1 : ℕ) - ((u.1 : ℕ) + 1)) + 1 := by omega
  rw [this, pow_succ, ← Nat.div_div_eq_div_mul, h2]
  omega

/-- A subtree with no bad node computes `M v_u`. -/
lemma part1 {𝔽 : Type} [Field 𝔽] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝔽)
    (x : Fin n → 𝔽) (b : ℕ) {h : ℕ} (y : Node h → Fin n → 𝔽) :
    ∀ k : ℕ, ∀ u : Node h, h - (u.1 : ℕ) ≤ k →
      (∀ u' : Node h, (u' = u ∨ u'.IsProperDesc u) → ¬ IsBad M x b y u') →
        y u = M *ᵥ nodeVec x b u := by
  intro k
  induction k with
  | zero =>
    intro u hk hno
    have hleaf : ¬ ((u.1 : ℕ) < h) := by omega
    have hnb := hno u (Or.inl rfl)
    unfold IsBad at hnb
    rw [dif_neg hleaf] at hnb
    exact not_not.mp hnb
  | succ k ih =>
    intro u hk hno
    by_cases hu : (u.1 : ℕ) < h
    · have hnb := hno u (Or.inl rfl)
      unfold IsBad at hnb
      rw [dif_pos hu] at hnb
      rw [not_not.mp hnb, nodeVec_child_add x b u hu, Matrix.mulVec_add]
      congr 1
      · apply ih
        · simp only [Node.child, Fin.val_mk]; omega
        · intro u' hu'
          apply hno
          right
          rcases hu' with rfl | hd
          · exact child_isProperDesc u hu false
          · exact isProperDesc_of_child u hu false u' hd
      · apply ih
        · simp only [Node.child, Fin.val_mk]; omega
        · intro u' hu'
          apply hno
          right
          rcases hu' with rfl | hd
          · exact child_isProperDesc u hu true
          · exact isProperDesc_of_child u hu true u' hd
    · have hnb := hno u (Or.inl rfl)
      unfold IsBad at hnb
      rw [dif_neg hu] at hnb
      exact not_not.mp hnb

end P2M_410b75f3

theorem solution {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n t R : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽))
    (V : Submodule 𝔽 (Fin n → 𝔽)) (x : Fin n → 𝔽) (b : ℕ) (hb : 1 ≤ b)
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (Ω : Table 𝔽 n G.length t R)
    (hG : Certified M G)
    (hgood : ∀ u : Node (treeHeight n b), nodeVec x b u ∈ WG V G →
      M *ᵥ nodeVec x b u ∈ candList O G Ω (nodeVec x b u))
    (u : Node (treeHeight n b)) (hu : IsMinimalBad M x b (selLabel M O G Ω x b) u) :
    (∀ hi : (u.1 : ℕ) < treeHeight n b,
      nodeVec x b u ∉ WG V G ∧
      selLabel M O G Ω x b (u.child hi false) + selLabel M O G Ω x b (u.child hi true) =
        M *ᵥ nodeVec x b u ∧
      Certified M (G ++ [(nodeVec x b u,
        selLabel M O G Ω x b (u.child hi false) + selLabel M O G Ω x b (u.child hi true))]) ∧
      Module.finrank 𝔽 (WG V G) + 1 ≤
        Module.finrank 𝔽 (WG V (G ++ [(nodeVec x b u,
          selLabel M O G Ω x b (u.child hi false) + selLabel M O G Ω x b (u.child hi true))]))) ∧
    (u.IsLeaf →
      nodeVec x b u ∉ WG V G ∧ wt (nodeVec x b u) ≤ b ∧
      ∀ z : Fin n → 𝔽, z ∉ WG V G →
        Certified M (G ++ [(z, M *ᵥ z)]) ∧
        Module.finrank 𝔽 (WG V (G ++ [(z, M *ᵥ z)])) = Module.finrank 𝔽 (WG V G) + 1) := by
  have hsel : ∀ w : Node (treeHeight n b), nodeVec x b w ∈ WG V G →
      selLabel M O G Ω x b w = M *ᵥ nodeVec x b w := by
    intro w hw
    exact P2M_410b75f3.select_eq_of_mem M _ _ (hgood w hw)
  obtain ⟨hbad, hmin⟩ := hu
  refine ⟨fun hi => ?_, fun hleaf => ?_⟩
  · -- internal minimal bad node
    have hc : ∀ c : Bool, selLabel M O G Ω x b (u.child hi c) =
        M *ᵥ nodeVec x b (u.child hi c) := by
      intro c
      apply P2M_410b75f3.part1 M x b _ _ _ le_rfl
      intro u' hu'
      apply hmin
      rcases hu' with rfl | hd
      · exact P2M_410b75f3.child_isProperDesc u hi c
      · exact P2M_410b75f3.isProperDesc_of_child u hi c u' hd
    have hsum : selLabel M O G Ω x b (u.child hi false) +
        selLabel M O G Ω x b (u.child hi true) = M *ᵥ nodeVec x b u := by
      rw [hc false, hc true, ← Matrix.mulVec_add, ← P2M_410b75f3.nodeVec_child_add]
    have hnot : nodeVec x b u ∉ WG V G := by
      intro hw
      unfold IsBad at hbad
      rw [dif_pos hi] at hbad
      exact hbad (by rw [hsel u hw, hsum])
    refine ⟨hnot, hsum, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp' | hp'
      · exact hG p hp'
      · simp only [List.mem_singleton] at hp'
        rw [hp']
        exact hsum
    · rw [P2M_410b75f3.finrank_WG_append V G _ hnot]
  · -- minimal bad leaf
    have hi : ¬ ((u.1 : ℕ) < treeHeight n b) := by
      unfold Node.IsLeaf at hleaf
      omega
    have hnot : nodeVec x b u ∉ WG V G := by
      intro hw
      unfold IsBad at hbad
      rw [dif_neg hi] at hbad
      exact hbad (hsel u hw)
    refine ⟨hnot, P2M_410b75f3.wt_leaf_le x b u hleaf, fun z hz => ⟨?_, ?_⟩⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp' | hp'
      · exact hG p hp'
      · simp only [List.mem_singleton] at hp'
        rw [hp']
    · exact P2M_410b75f3.finrank_WG_append V G (z, M *ᵥ z) hz

