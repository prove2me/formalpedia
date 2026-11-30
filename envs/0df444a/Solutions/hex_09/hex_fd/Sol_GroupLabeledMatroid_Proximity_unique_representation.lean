-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.unique_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:32:48.675319+00:00
-- url     : https://prove2.me/submissions/bf77a619-8ca8-4d23-aabc-791914613450

import Definitions.hex_7e.hex_85.Def_GroupLabeledMatroid_Proximity_ContractionFiltration
open scoped Pointwise

open GroupLabeledMatroid.Proximity

namespace P2M_L9

set_option linter.unusedSectionVars false

variable {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

lemma mem_basePrefix {r : ℕ} (b : Fin r → E) (k : ℕ) (x : E) :
    x ∈ basePrefix b k ↔ ∃ j : Fin r, j.val < k ∧ b j = x := by
  simp [basePrefix]

lemma basePrefix_succ {r : ℕ} (b : Fin r → E) (i : Fin r) :
    basePrefix b (i.val + 1) = insert (b i) (basePrefix b i.val) := by
  ext x
  simp only [mem_basePrefix, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact Or.inr ⟨j, h, rfl⟩
    · left; congr 1; exact Fin.ext h
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self _, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

lemma mem_B {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) (j : Fin r) : b j ∈ B := by
  rw [← horder.2.1]; simp

lemma basePrefix_subset {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) (k : ℕ) : basePrefix b k ⊆ B := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := (mem_basePrefix b k x).1 hx
  exact mem_B horder j

lemma not_mem_basePrefix {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) (i : Fin r) : b i ∉ basePrefix b i.val := by
  rw [mem_basePrefix]
  rintro ⟨j, hj, hji⟩
  have := horder.1 hji
  subst this
  omega

lemma basePrefix_r {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) : basePrefix b r = B := by
  rw [← horder.2.1]
  ext x
  simp only [mem_basePrefix, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.isLt, h⟩⟩

lemma suffix_eq_insert {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) (i : Fin r) :
    suffix B b i.val = insert (b i) (suffix B b (i.val + 1)) := by
  ext x
  simp only [suffix, Finset.mem_sdiff, Finset.mem_insert, basePrefix_succ b i]
  constructor
  · rintro ⟨hxB, hx⟩
    by_cases h : x = b i
    · exact Or.inl h
    · exact Or.inr ⟨hxB, by simp [h, hx]⟩
  · rintro (rfl | ⟨hxB, hx⟩)
    · exact ⟨mem_B horder i, not_mem_basePrefix horder i⟩
    · exact ⟨hxB, fun h => hx (Or.inr h)⟩

lemma not_mem_suffix_succ {r : ℕ} (B : Finset E) (b : Fin r → E) (i : Fin r) :
    b i ∉ suffix B b (i.val + 1) := by
  simp [suffix, basePrefix_succ b i]

lemma stageMinor_succ {r : ℕ} (M : Matroid E) (b : Fin r → E) (i : Fin r) :
    stageMinor M b (i.val + 1) = (stageMinor M b i.val).contract {b i} := by
  unfold stageMinor
  rw [Matroid.contract_contract, basePrefix_succ b i, Finset.coe_insert, Set.union_singleton]

lemma prefix_indep {r : ℕ} {M : Matroid E} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (hBb : M.IsBase (B : Set E)) (horder : IsCostOrder c B b) (k : ℕ) :
    M.Indep (basePrefix b k : Set E) :=
  hBb.indep.subset (Finset.coe_subset.2 (basePrefix_subset horder k))

lemma suffix_isBase {r : ℕ} {M : Matroid E} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (hBb : M.IsBase (B : Set E)) (horder : IsCostOrder c B b) (k : ℕ) :
    (stageMinor M b k).IsBase (suffix B b k : Set E) := by
  unfold stageMinor
  rw [(prefix_indep hBb horder k).contract_isBase_iff]
  constructor
  · rw [← Finset.coe_union, suffix, Finset.sdiff_union_of_subset (basePrefix_subset horder k)]
    exact hBb
  · rw [suffix, Finset.coe_sdiff]; exact Set.disjoint_sdiff_left

lemma sum_split {β : Type*} [AddCommMonoid β] {r : ℕ} {c : E → ℝ} {B : Finset E}
    {b : Fin r → E} (horder : IsCostOrder c B b) (k : ℕ) (f : E → β) :
    ∑ x ∈ B, f x = ∑ x ∈ suffix B b k, f x + ∑ x ∈ basePrefix b k, f x := by
  simp only [suffix]
  rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (basePrefix_subset horder _)]

lemma suffix_r {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) : suffix B b r = ∅ := by
  simp [suffix, basePrefix_r horder]

lemma isBase_stageMinor_r {r : ℕ} {M : Matroid E} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (hBb : M.IsBase (B : Set E)) (horder : IsCostOrder c B b) {A : Finset E}
    (hA : (stageMinor M b r).IsBase (A : Set E)) : A = ∅ := by
  unfold stageMinor at hA
  rw [basePrefix_r horder, hBb.indep.contract_isBase_iff] at hA
  obtain ⟨h1, h2⟩ := hA
  have h3 : (A : Set E) ∪ B = B := (hBb.eq_of_subset_isBase h1 Set.subset_union_right).symm
  have hsub : (A : Set E) ⊆ B := by rw [← h3]; exact Set.subset_union_left
  have h4 := disjoint_self.1 (h2.mono_right hsub)
  exact Finset.coe_eq_empty.1 h4

lemma mem_stageS_iff {r : ℕ} (M : Matroid E) (ℓ : E → G) (c : E → ℝ) {B : Finset E}
    {b : Fin r → E} (hBb : M.IsBase (B : Set E)) (horder : IsCostOrder c B b) (k : ℕ) (s : G) :
    s ∈ stageS M ℓ c B b k ↔ ∃ A : Finset E, (stageMinor M b k).IsBase (A : Set E) ∧
      labelSum ℓ A = s ∧ costSum c A ≤ costSum c (suffix B b k) := by
  unfold stageS
  split_ifs with hkr
  · subst hkr
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      have hb := suffix_isBase (M := M) hBb horder k
      rw [suffix_r horder] at hb ⊢
      exact ⟨∅, hb, by simp [labelSum], le_rfl⟩
    · rintro ⟨A, hA, rfl, -⟩
      rw [isBase_stageMinor_r hBb horder hA]
      simp [labelSum]
  · unfold labelsUnder
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨A, ⟨-, hA, hc⟩, rfl⟩
      exact ⟨A, hA, rfl, hc⟩
    · rintro ⟨A, hA, rfl, hc⟩
      refine ⟨A, ⟨?_, hA, hc⟩, rfl⟩
      intro x hx
      simp only [ground, Set.mem_toFinset]
      exact hA.subset_ground (Finset.mem_coe.2 hx)

lemma mem_stageR {r : ℕ} (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (b : Fin r → E) (i : Fin r)
    (h : G) (e : E) :
    e ∈ stageR M ℓ c b i.val h ↔ e ∈ stageColor M ℓ b i.val h ∧ c e ≤ c (b i) := by
  unfold stageR
  rw [dif_pos i.isLt, Finset.mem_filter]

lemma mem_stageColor {r : ℕ} (M : Matroid E) (ℓ : E → G) (b : Fin r → E) (k : ℕ)
    (h : G) (e : E) :
    e ∈ stageColor M ℓ b k h ↔ (e ∈ M.E ∧ ℓ e = h) ∧ e ∉ basePrefix b k := by
  unfold stageColor colorClass ground
  simp

lemma core9 {r : ℕ} (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (B : Finset E)
    (hB : IsUniqueLabelMinimum M ℓ c B) (b : Fin r → E) (horder : IsCostOrder c B b)
    (i : Fin r) (s : G) (hs : s ∈ stageS M ℓ c B b (i.val + 1)) (h : G)
    (hh : h ∈ stageH M ℓ c b i) :
    ∃ (A : Finset E) (e : E),
        (stageMinor M b (i.val + 1)).IsBase (A : Set E) ∧ labelSum ℓ A = s ∧
        ℓ e = h ∧ e ∉ A ∧ (stageMinor M b i.val).IsBase ((insert e A : Finset E) : Set E) ∧
        costSum c (insert e A) ≤ costSum c (suffix B b i.val) := by
  classical
  obtain ⟨A, hA, rfl, hcA⟩ := (mem_stageS_iff M ℓ c hB.1 horder _ s).1 hs
  have hsuf := suffix_isBase (M := M) hB.1 horder i.val
  have hbi : (stageMinor M b i.val).Indep {b i} :=
    hsuf.indep.subset (by rw [suffix_eq_insert horder i]; simp)
  have hA' := hA
  rw [stageMinor_succ, hbi.contract_isBase_iff] at hA'
  obtain ⟨hAb, hdisj⟩ := hA'
  have hbiA : b i ∉ (A : Set E) := Set.disjoint_singleton_right.1 hdisj
  have hAN : (stageMinor M b i.val).Indep (A : Set E) := hAb.indep.subset Set.subset_union_left
  have hX : (stageMinor M b i.val).IsBase (insert (b i) (A : Set E)) := by
    rwa [Set.insert_eq, Set.union_comm]
  have hbcl : b i ∉ (stageMinor M b i.val).closure (A : Set E) :=
    ((hAN.insert_indep_iff_of_notMem hbiA).1 hX.indep).2
  unfold stageH at hh
  rw [Finset.mem_filter] at hh
  obtain ⟨-, hcl⟩ := hh
  have hns : ¬ ((stageR M ℓ c b i.val h : Finset E) : Set E) ⊆
      (stageMinor M b i.val).closure (A : Set E) := by
    intro hsub
    exact hbcl (Matroid.closure_subset_closure_of_subset_closure hsub hcl)
  obtain ⟨e, heR, heA⟩ := Set.not_subset.1 hns
  have heR' := (mem_stageR M ℓ c b i h e).1 heR
  have heC := (mem_stageColor M ℓ b i.val h e).1 heR'.1
  have heE : e ∈ (stageMinor M b i.val).E := by
    unfold stageMinor
    rw [Matroid.contract_ground]
    exact ⟨heC.1.1, heC.2⟩
  have heA' : e ∉ A := fun hm =>
    heA ((stageMinor M b i.val).subset_closure (A : Set E) hAN.subset_ground hm)
  refine ⟨A, e, hA, rfl, heC.1.2, heA', ?_, ?_⟩
  · have := hX.exchange_base_of_notMem_closure (Set.mem_insert _ _) (f := e)
      (by rwa [Set.insert_sdiff_self_of_notMem hbiA]) heE
    rw [Set.insert_sdiff_self_of_notMem hbiA] at this
    rw [Finset.coe_insert]; exact this
  · unfold costSum at hcA ⊢
    rw [Finset.sum_insert heA', suffix_eq_insert horder i,
      Finset.sum_insert (not_mem_suffix_succ B b i)]
    linarith [heR'.2]

end P2M_L9

theorem solution {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (B : Finset E)
    (hB : IsUniqueLabelMinimum M ℓ c B) {r : ℕ} (hr : 0 < r)
    (b : Fin r → E) (horder : IsCostOrder c B b) (i : Fin r) :
    ∃! p : G × G,
      p.1 ∈ stageS M ℓ c B b (i.val + 1) ∧ p.2 ∈ stageH M ℓ c b i ∧
      p.1 + p.2 = labelSum ℓ (suffix B b i.val) := by
  classical
  have hbiB := P2M_L9.mem_B horder i
  have hbiE : b i ∈ M.E := hB.1.subset_ground (Finset.mem_coe.2 hbiB)
  refine ⟨(labelSum ℓ (suffix B b (i.val + 1)), ℓ (b i)), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [P2M_L9.mem_stageS_iff M ℓ c hB.1 horder]
    exact ⟨_, P2M_L9.suffix_isBase hB.1 horder _, rfl, le_rfl⟩
  · unfold stageH
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem ℓ (by simp [ground, hbiE]), ?_⟩
    dsimp only
    apply Matroid.mem_closure_of_mem'
    · rw [Finset.mem_coe, P2M_L9.mem_stageR, P2M_L9.mem_stageColor]
      exact ⟨⟨⟨hbiE, rfl⟩, P2M_L9.not_mem_basePrefix horder i⟩, le_rfl⟩
    · unfold stageMinor
      rw [Matroid.contract_ground]
      exact ⟨hbiE, P2M_L9.not_mem_basePrefix horder i⟩
  · show labelSum ℓ (suffix B b (i.val + 1)) + ℓ (b i) = labelSum ℓ (suffix B b i.val)
    unfold labelSum
    rw [P2M_L9.suffix_eq_insert horder i, Finset.sum_insert (P2M_L9.not_mem_suffix_succ B b i),
      add_comm]
  · rintro ⟨s, h⟩ ⟨hs, hh, hsum⟩
    obtain ⟨A, e, hA, rfl, rfl, heA, hbase, hcost⟩ :=
      P2M_L9.core9 M ℓ c B hB b horder i s hs h hh
    have hP := P2M_L9.prefix_indep hB.1 horder i.val
    unfold stageMinor at hbase
    rw [hP.contract_isBase_iff] at hbase
    obtain ⟨hB', hdisj'⟩ := hbase
    have hdisjF : Disjoint (insert e A) (basePrefix b i.val) := Finset.disjoint_coe.1 hdisj'
    have hB'base : M.IsBase ((insert e A ∪ basePrefix b i.val : Finset E) : Set E) := by
      rw [Finset.coe_union]; exact hB'
    have hlab : labelSum ℓ (insert e A ∪ basePrefix b i.val) = labelSum ℓ B := by
      unfold labelSum at hsum ⊢
      simp only at hsum
      rw [Finset.sum_union hdisjF, Finset.sum_insert heA, P2M_L9.sum_split horder i.val ℓ, ← hsum, add_comm (ℓ e)]
    have hc : costSum c (insert e A ∪ basePrefix b i.val) ≤ costSum c B := by
      unfold costSum at hcost ⊢
      rw [Finset.sum_union hdisjF, P2M_L9.sum_split horder i.val c]
      linarith
    obtain ⟨hle, heq⟩ := hB.2 _ hB'base hlab
    have hBB : insert e A ∪ basePrefix b i.val = B := heq (le_antisymm hc hle)
    have hEA : insert e A = suffix B b i.val := by
      rw [← Finset.union_sdiff_cancel_right hdisjF, hBB]; rfl
    have hbiIns : b i ∈ insert e A := by
      rw [hEA, P2M_L9.suffix_eq_insert horder i]; exact Finset.mem_insert_self _ _
    have hbiA : b i ∉ A := by
      intro hm
      have := hA.subset_ground (Finset.mem_coe.2 hm)
      unfold stageMinor at this
      rw [Matroid.contract_ground] at this
      exact this.2 (by rw [P2M_L9.basePrefix_succ b i]; simp)
    have hebi : e = b i := by
      rcases Finset.mem_insert.1 hbiIns with h | h
      · exact h.symm
      · exact absurd h hbiA
    subst hebi
    have hAs : A = suffix B b (i.val + 1) := by
      have := congrArg (fun X => Finset.erase X (b i)) hEA
      try dsimp only at this
      rw [Finset.erase_insert heA, P2M_L9.suffix_eq_insert horder i,
        Finset.erase_insert (P2M_L9.not_mem_suffix_succ B b i)] at this
      exact this
    rw [hAs]
