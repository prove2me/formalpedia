-- Prove2me | solution 1 for UnionShapley.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:30:50.189735+00:00
-- url     : https://prove2.me/submissions/50ba89a9-ce78-43ba-8a90-f5789fcc7661

import Mathlib
import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

open UnionShapley

namespace US3

lemma split_ne (φ : GroupValue) (ψ : PlayerValue) (h : IsSequentialExtension φ ψ)
    (N : Finset ℕ) (v : Game) (S1 S2 : Finset ℕ) (hd : Disjoint S1 S2) (hsub : S1 ∪ S2 ⊆ N)
    (h1 : S1.Nonempty) (h2 : S2.Nonempty) :
    φ N v (S1 ∪ S2) = φ N v S1 + φ (N \ S1) v S2 := by
  set M := S1.sup id + 1 with hM
  have hS1 : ∀ x ∈ S1, x < M := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  let r : ℕ → ℕ := fun x => if x ∈ S1 then x else x + M
  have hord : IsOrderOn (S1 ∪ S2) r := by
    intro i _ j _ hij
    simp only [r] at hij
    by_cases a : i ∈ S1 <;> by_cases b : j ∈ S1 <;> simp only [a, b, if_true, if_false] at hij
    · exact hij
    · have := hS1 i a; omega
    · have := hS1 j b; omega
    · omega
  have e := h N v (S1 ∪ S2) hsub (h1.mono Finset.subset_union_left) r hord
  have e1 := h N v S1 (Finset.subset_union_left.trans hsub) h1 id (fun i _ j _ h => h)
  have hsub2 : S2 ⊆ N \ S1 := by
    intro x hx
    exact Finset.mem_sdiff.2 ⟨hsub (Finset.mem_union_right _ hx), Finset.disjoint_right.1 hd hx⟩
  have e2 := h (N \ S1) v S2 hsub2 h2 id (fun i _ j _ h => h)
  rw [e, e1, e2, Finset.sum_union hd]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have : predecessors (S1 ∪ S2) r i = predecessors S1 id i := by
      ext x
      simp only [predecessors, Finset.mem_filter, Finset.mem_union, r, id, hi, if_true]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · simp only [hx, if_true] at hlt; exact ⟨hx, hlt⟩
        · have : x ∉ S1 := Finset.disjoint_right.1 hd hx
          simp only [this, if_false] at hlt; have := hS1 i hi; omega
      · rintro ⟨hx, hlt⟩
        simp only [hx, if_true]; exact ⟨by simp [hx], hlt⟩
    rw [this]
  · apply Finset.sum_congr rfl
    intro i hi
    have hiS1 : i ∉ S1 := Finset.disjoint_right.1 hd hi
    have : N \ predecessors (S1 ∪ S2) r i = (N \ S1) \ predecessors S2 id i := by
      ext x
      simp only [predecessors, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union, r, id, hiS1,
        if_false]
      by_cases hx1 : x ∈ S1
      · have := hS1 x hx1
        simp [hx1]
        intro _
        omega
      · by_cases hx2 : x ∈ S2
        · simp [hx1, hx2]
        · simp [hx1, hx2]
    rw [this]


lemma split_g (φ : GroupValue) (ψ : PlayerValue) (h : IsSequentialExtension φ ψ)
    (N : Finset ℕ) (v : Game) (S1 S2 : Finset ℕ) (hd : Disjoint S1 S2) (hsub : S1 ∪ S2 ⊆ N) :
    groupEval φ N v (S1 ∪ S2) = groupEval φ N v S1 + groupEval φ (N \ S1) v S2 := by
  rcases S1.eq_empty_or_nonempty with rfl | h1
  · simp [groupEval]
  rcases S2.eq_empty_or_nonempty with rfl | h2
  · simp [groupEval]
  · have := split_ne φ ψ h N v S1 S2 hd hsub h1 h2
    have h3 : (S1 ∪ S2).Nonempty := h1.mono Finset.subset_union_left
    simp only [groupEval, h1, h2, h3, if_true]
    exact this

lemma loc_g (φ : GroupValue) (A : Finset ℕ) (w : Game) (X : Finset ℕ) :
    groupEval φ A (restrictGame A w) X = groupEval φ A w X := by
  unfold groupEval
  split_ifs
  · exact (φ.is_local A w X).symm
  · rfl

lemma fwd (φ : GroupValue) (ψ : PlayerValue) (h : IsSequentialExtension φ ψ) :
    GroupBalancedContributions φ := by
  intro N v S T hS hT
  rw [loc_g, loc_g]
  have hCA : S ∩ T ∪ S \ T = S := by ext x; simp; tauto
  have hCB : S ∩ T ∪ T \ S = T := by ext x; simp; tauto
  have d1 : Disjoint (S ∩ T) (S \ T) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; tauto
  have d2 : Disjoint (S ∩ T) (T \ S) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; tauto
  have d3 : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; tauto
  have e1 := split_g φ ψ h N v _ _ d1 (by rw [hCA]; exact hS)
  have e2 := split_g φ ψ h N v _ _ d2 (by rw [hCB]; exact hT)
  rw [hCA] at e1
  rw [hCB] at e2
  have hAB : S \ T ∪ T \ S ⊆ N \ (S ∩ T) := by
    intro x hx
    simp at hx ⊢
    rcases hx with hx | hx
    · exact ⟨hS hx.1, fun _ => hx.2⟩
    · exact ⟨hT hx.1, fun h' => absurd h' hx.2⟩
  have e3 := split_g φ ψ h (N \ (S ∩ T)) v _ _ d3 hAB
  have e4 := split_g φ ψ h (N \ (S ∩ T)) v _ _ d3.symm
    (by rw [Finset.union_comm]; exact hAB)
  rw [Finset.union_comm] at e4
  have s1 : N \ T = (N \ (S ∩ T)) \ (T \ S) := by ext x; simp; tauto
  have s2 : N \ S = (N \ (S ∩ T)) \ (S \ T) := by ext x; simp; tauto
  rw [s1, s2, e1, e2]
  linarith

lemma restrict_restrict (A B : Finset ℕ) (hAB : A ⊆ B) (v : Game) :
    restrictGame A (restrictGame B v) = restrictGame A v := by
  cases v with
  | mk w hw =>
    simp only [restrictGame, Game.mk.injEq]
    funext T
    rw [Finset.inter_assoc, Finset.inter_eq_left.2 hAB]


lemma key_K (φ : GroupValue) (hB : GroupBalancedContributions φ) (N : Finset ℕ) (v : Game)
    (S : Finset ℕ) (i : ℕ) (hS : S ⊆ N) (hi : i ∈ S) :
    φ N v S = φ N v {i} + groupEval φ (N.erase i) v (S.erase i) := by
  have hN : i ∈ N := hS hi
  have h := hB N v S {i} hS (by simpa using hN)
  rw [loc_g, loc_g] at h
  have e0 : ({i} : Finset ℕ) \ S = ∅ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hx⟩; exact hx hi
  rw [e0] at h
  have h1 : groupEval φ N v S = φ N v S := by unfold groupEval; rw [if_pos ⟨i, hi⟩]
  have h2 : groupEval φ N v {i} = φ N v {i} := by simp [groupEval]
  have h3 : groupEval φ (N \ S) v ∅ = 0 := by simp [groupEval]
  rw [h1, h2, h3] at h
  simp only [Finset.sdiff_singleton_eq_erase] at h
  linarith

noncomputable def mkψ (φ : GroupValue) : PlayerValue :=
  ⟨fun N v i => if i ∈ N then φ N v {i} else 0, by
    intro N v i
    by_cases hi : i ∈ N
    · simp only [hi, if_true]; exact φ.is_local N v {i}
    · simp [hi]⟩

lemma mkψ_apply (φ : GroupValue) (N : Finset ℕ) (v : Game) (i : ℕ) :
    mkψ φ N v i = if i ∈ N then φ N v {i} else 0 := rfl

lemma bwd (φ : GroupValue) (hB : GroupBalancedContributions φ) :
    IsSequentialExtension φ (mkψ φ) := by
  intro N v S
  induction S using Finset.strongInduction generalizing N v with
  | H S ih =>
  intro hS hne rank hord
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S rank hne
  have hpred0 : predecessors S rank i0 = ∅ := by
    ext x
    simp only [predecessors, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hx; exact hmin x hx
  have hpredj : ∀ j ∈ S.erase i0, predecessors S rank j = insert i0 (predecessors (S.erase i0) rank j) := by
    intro j hj
    have hjS := Finset.mem_of_mem_erase hj
    have hne' : j ≠ i0 := Finset.ne_of_mem_erase hj
    have hlt : rank i0 < rank j := by
      rcases (hmin j hjS).lt_or_eq with h | h
      · exact h
      · exact absurd (hord i0 hi0 j hjS h).symm hne'
    ext x
    simp only [predecessors, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hx, h⟩
      by_cases hx0 : x = i0
      · exact Or.inl hx0
      · exact Or.inr ⟨⟨hx0, hx⟩, h⟩
    · rintro (rfl | ⟨⟨_, hx⟩, h⟩)
      · exact ⟨hi0, hlt⟩
      · exact ⟨hx, h⟩
  have termeq : ∀ j ∈ S, mkψ φ (N \ predecessors S rank j) (restrictGame (N \ predecessors S rank j) v) j
      = φ (N \ predecessors S rank j) (restrictGame (N \ predecessors S rank j) v) {j} := by
    intro j hj
    rw [mkψ_apply, if_pos]
    refine Finset.mem_sdiff.2 ⟨hS hj, ?_⟩
    simp [predecessors]
  have hK := key_K φ hB N v S i0 hS hi0
  rw [← Finset.add_sum_erase S _ hi0, termeq i0 hi0, hpred0]
  have t0 : φ (N \ ∅) (restrictGame (N \ ∅) v) {i0} = φ N v {i0} := by
    rw [Finset.sdiff_empty]; exact (φ.is_local N v {i0}).symm
  rw [t0, hK]
  congr 1
  rcases (S.erase i0).eq_empty_or_nonempty with he | hne2
  · rw [he]; simp [groupEval]
  · have hsub : S.erase i0 ⊂ S := Finset.erase_ssubset hi0
    have hih := ih (S.erase i0) hsub (N.erase i0) (restrictGame (N.erase i0) v)
      ((Finset.erase_subset_erase _ hS)) hne2 rank
      (fun a ha b hb h => hord a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) h)
    simp only [groupEval, hne2, if_true]
    rw [(φ.is_local (N.erase i0) v (S.erase i0)), hih]
    apply Finset.sum_congr rfl
    intro j hj
    have hjS := Finset.mem_of_mem_erase hj
    rw [termeq j hjS]
    have hX : (N.erase i0) \ predecessors (S.erase i0) rank j = N \ predecessors S rank j := by
      rw [hpredj j hj]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    have hXsub : (N.erase i0) \ predecessors (S.erase i0) rank j ⊆ N.erase i0 := Finset.sdiff_subset
    have hmem : j ∈ N \ predecessors S rank j :=
      Finset.mem_sdiff.2 ⟨hS hjS, by simp [predecessors]⟩
    rw [restrict_restrict _ _ hXsub, hX, mkψ_apply, if_pos hmem]


lemma pot_fwd (φ : GroupValue) (ψ : PlayerValue) (h : IsSequentialExtension φ ψ) :
    IsPotential φ := by
  refine ⟨fun N w => groupEval φ N w N, ?_, ?_⟩
  · intro v; simp [groupEval]
  · intro N v S hS hne
    have hd : Disjoint S (N \ S) := Finset.disjoint_sdiff
    have hU : S ∪ N \ S = N := Finset.union_sdiff_of_subset hS
    have e := split_g φ ψ h N v S (N \ S) hd (by rw [hU])
    rw [hU] at e
    simp only [loc_g]
    have h1 : groupEval φ N v S = φ N v S := by unfold groupEval; rw [if_pos hne]
    rw [e, h1]
    ring

lemma pot_bc (φ : GroupValue) (hP : IsPotential φ) : GroupBalancedContributions φ := by
  obtain ⟨f, hf0, hf⟩ := hP
  have hg : ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N →
      groupEval φ N v S = f N (restrictGame N v) - f (N \ S) (restrictGame (N \ S) v) := by
    intro N v S hS
    unfold groupEval
    split_ifs with hne
    · exact hf N v S hS hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne; simp
  intro N v S T hS hT
  rw [hg N v S hS, hg N v T hT, hg (N \ T) _ (S \ T) (Finset.sdiff_subset_sdiff hS le_rfl),
    hg (N \ S) _ (T \ S) (Finset.sdiff_subset_sdiff hT le_rfl)]
  rw [restrict_restrict _ _ (le_refl _), restrict_restrict _ _ (le_refl _),
    restrict_restrict _ _ Finset.sdiff_subset, restrict_restrict _ _ Finset.sdiff_subset]
  have e1 : (N \ T) \ (S \ T) = N \ (S ∪ T) := by ext x; simp; tauto
  have e2 : (N \ S) \ (T \ S) = N \ (S ∪ T) := by ext x; simp; tauto
  rw [e1, e2]
  ring

end US3

theorem solution (φ : GroupValue) :
    (∃ ψ : PlayerValue, IsSequentialExtension φ ψ) ↔ IsPotential φ :=
  ⟨fun ⟨ψ, h⟩ => US3.pot_fwd φ ψ h, fun h => ⟨_, US3.bwd φ (US3.pot_bc φ h)⟩⟩
