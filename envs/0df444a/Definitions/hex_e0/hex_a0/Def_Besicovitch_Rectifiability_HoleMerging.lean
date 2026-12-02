-- Prove2me | Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
-- name    : Besicovitch_Rectifiability_HoleMerging
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:09:12.152367+00:00
-- url     : https://prove2.me/theorems/e0a0968e-e33d-59a7-bde5-0204e1f378d2
-- title:
--   Hole Merging
-- statement:
--   Definitions and structural lemmas for Hole Merging, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/HoleMerging.lean

module
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Mathlib.Order.Partition.Finpartition
public import Theorems.hex_97.hex_c2.Thm_Besicovitch_ediam_openConvexHull
public import Theorems.hex_07.hex_0c.Thm_Besicovitch_subset_openConvexHull

set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology Set
open scoped ENNReal
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def clusterUnion (U : ℕ → Set E)
    (s : Finset ℕ) : Set E :=
  ⋃ i ∈ s, U i
def clusterHull (U : ℕ → Set E)
    (s : Finset ℕ) : Set E :=
  openConvexHull (clusterUnion U s)
omit [NormedSpace ℝ E] in
theorem isOpen_clusterUnion {U : ℕ → Set E}
    (hU : ∀ i, IsOpen (U i))
    (s : Finset ℕ) : IsOpen (clusterUnion U s) := by
  exact isOpen_biUnion fun i _ ↦ hU i
theorem clusterUnion_subset_clusterHull {U : ℕ → Set E}
    (hU : ∀ i, IsOpen (U i)) (s : Finset ℕ) :
    clusterUnion U s ⊆ clusterHull U s :=
  subset_openConvexHull (isOpen_clusterUnion hU s)
theorem ediam_clusterHull {U : ℕ → Set E}
    (hU : ∀ i, IsOpen (U i))
    (s : Finset ℕ) : Metric.ediam (clusterHull U s) = Metric.ediam (clusterUnion U s) :=
  ediam_openConvexHull (isOpen_clusterUnion hU s)
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem clusterUnion_union (U : ℕ → Set E)
    (s t : Finset ℕ) :
    clusterUnion U (s ∪ t) = clusterUnion U s ∪ clusterUnion U t := by
  ext x
  simp only [clusterUnion, mem_iUnion, Finset.mem_union, exists_prop]
  aesop
theorem ediam_clusterHull_union_le {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i)) {s t : Finset ℕ}
    (hst : (clusterHull U s ∩ clusterHull U t).Nonempty) :
    Metric.ediam (clusterHull U (s ∪ t)) ≤
      Metric.ediam (clusterHull U s) + Metric.ediam (clusterHull U t) := by
  rw [ediam_clusterHull hUopen, clusterUnion_union]
  calc
    Metric.ediam (clusterUnion U s ∪ clusterUnion U t) ≤
        Metric.ediam (clusterHull U s ∪ clusterHull U t) :=
      Metric.ediam_mono (union_subset_union (clusterUnion_subset_clusterHull hUopen s)
        (clusterUnion_subset_clusterHull hUopen t))
    _ ≤ Metric.ediam (clusterHull U s) + Metric.ediam (clusterHull U t) :=
      Metric.ediam_union_le hst
def GoodPartition (U : ℕ → Set E) {s : Finset ℕ}
    (P : Finpartition s) : Prop :=
  ∀ t ∈ P.parts, Metric.ediam (clusterHull U t) ≤ ∑ i ∈ t, Metric.ediam (U i)
def mergePartsFinset {s : Finset ℕ} (P : Finpartition s) (a b : Finset ℕ) :
    Finset (Finset ℕ) :=
  insert (a ∪ b) ((P.parts.erase a).erase b)
theorem mergeParts_subset {s : Finset ℕ} (P : Finpartition s) {a b t : Finset ℕ}
    (ha : a ∈ P.parts) (hb : b ∈ P.parts) (ht : t ∈ mergePartsFinset P a b) : t ⊆ s := by
  simp only [mergePartsFinset, Finset.mem_insert, Finset.mem_erase] at ht
  rcases ht with rfl | ⟨_, _, ht⟩
  · exact Finset.union_subset (P.subset ha) (P.subset hb)
  · exact P.subset ht
theorem mergeParts_existsUnique {s : Finset ℕ} (P : Finpartition s) {a b : Finset ℕ}
    (ha : a ∈ P.parts) (hb : b ∈ P.parts) (_hab : a ≠ b) {i : ℕ} (hi : i ∈ s) :
    ∃! t ∈ mergePartsFinset P a b, i ∈ t := by
  obtain ⟨p, ⟨hp, hip⟩, hp_unique⟩ := P.existsUnique_mem hi
  by_cases hpa : p = a
  · subst p
    refine ⟨a ∪ b, ⟨by simp [mergePartsFinset], Finset.mem_union_left _ hip⟩, ?_⟩
    rintro t ⟨ht, hit⟩
    simp only [mergePartsFinset, Finset.mem_insert, Finset.mem_erase] at ht
    rcases ht with rfl | ⟨htb, hta, htP⟩
    · rfl
    · exact (hta (hp_unique t ⟨htP, hit⟩)).elim
  · by_cases hpb : p = b
    · subst p
      refine ⟨a ∪ b, ⟨by simp [mergePartsFinset], Finset.mem_union_right _ hip⟩, ?_⟩
      rintro t ⟨ht, hit⟩
      simp only [mergePartsFinset, Finset.mem_insert, Finset.mem_erase] at ht
      rcases ht with rfl | ⟨htb, _, htP⟩
      · rfl
      · exact (htb (hp_unique t ⟨htP, hit⟩)).elim
    · have hpmerged : p ∈ mergePartsFinset P a b := by
        simp [mergePartsFinset, hp, hpa, hpb]
      refine ⟨p, ⟨hpmerged, hip⟩, ?_⟩
      rintro t ⟨ht, hit⟩
      simp only [mergePartsFinset, Finset.mem_insert, Finset.mem_erase] at ht
      rcases ht with rfl | ⟨_, _, htP⟩
      · rcases Finset.mem_union.mp hit with hia | hib
        · exact (hpa (hp_unique a ⟨ha, hia⟩).symm).elim
        · exact (hpb (hp_unique b ⟨hb, hib⟩).symm).elim
      · exact hp_unique t ⟨htP, hit⟩
theorem empty_notMem_mergeParts {s : Finset ℕ} (P : Finpartition s)
    {a b : Finset ℕ} (ha : a ∈ P.parts) : ∅ ∉ mergePartsFinset P a b := by
  intro h
  simp only [mergePartsFinset, Finset.mem_insert, Finset.mem_erase] at h
  rcases h with h | ⟨_, _, hP⟩
  · exact P.ne_empty ha (Finset.union_eq_empty.mp h.symm).1
  · exact P.bot_notMem hP
def mergeParts {s : Finset ℕ} (P : Finpartition s) {a b : Finset ℕ}
    (ha : a ∈ P.parts) (hb : b ∈ P.parts) (hab : a ≠ b) : Finpartition s :=
  Finpartition.ofExistsUnique (mergePartsFinset P a b)
    (fun _ ht ↦ mergeParts_subset P ha hb ht)
    (fun _ hi ↦ mergeParts_existsUnique P ha hb hab hi) (empty_notMem_mergeParts P ha)
theorem parts_mergeParts {s : Finset ℕ} (P : Finpartition s) {a b : Finset ℕ}
    (ha : a ∈ P.parts) (hb : b ∈ P.parts) (hab : a ≠ b) :
    (mergeParts P ha hb hab).parts = mergePartsFinset P a b :=
  rfl
theorem le_mergeParts {s : Finset ℕ} (P : Finpartition s) {a b : Finset ℕ}
    (ha : a ∈ P.parts) (hb : b ∈ P.parts) (hab : a ≠ b) :
    P ≤ mergeParts P ha hb hab := by
  intro t ht
  by_cases hta : t = a
  · subst t
    exact ⟨a ∪ b, by simp [parts_mergeParts, mergePartsFinset], Finset.subset_union_left⟩
  · by_cases htb : t = b
    · subst t
      exact ⟨a ∪ b, by simp [parts_mergeParts, mergePartsFinset], Finset.subset_union_right⟩
    · exact ⟨t, by simp [parts_mergeParts, mergePartsFinset, ht, hta, htb], Subset.rfl⟩
theorem card_mergeParts {s : Finset ℕ} (P : Finpartition s) {a b : Finset ℕ}
    (ha : a ∈ P.parts) (hb : b ∈ P.parts) (hab : a ≠ b) :
    (mergeParts P ha hb hab).parts.card + 1 = P.parts.card := by
  rw [parts_mergeParts, mergePartsFinset]
  have hab_union : a ∪ b ∉ (P.parts.erase a).erase b := by
    intro h
    have huP : a ∪ b ∈ P.parts := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have haub : a = a ∪ b := by
      apply P.disjoint.eq_of_le ha huP (P.ne_empty ha)
      exact Finset.subset_union_left
    have hbsub : b ⊆ a := by rw [haub]; exact Finset.subset_union_right
    exact hab (P.disjoint.eq_of_le hb ha (P.ne_empty hb) hbsub).symm
  have hcard : 1 < P.parts.card :=
    Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
  rw [Finset.card_insert_of_notMem hab_union, Finset.card_erase_of_mem
    (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha]
  omega
theorem good_mergeParts {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {s : Finset ℕ} {P : Finpartition s} (hP : GoodPartition U P) {a b : Finset ℕ}
    (ha : a ∈ P.parts) (hb : b ∈ P.parts) (hab : a ≠ b)
    (hinter : (clusterHull U a ∩ clusterHull U b).Nonempty) :
    GoodPartition U (mergeParts P ha hb hab) := by
  intro t ht
  simp only [parts_mergeParts, mergePartsFinset, Finset.mem_insert, Finset.mem_erase] at ht
  rcases ht with rfl | ⟨_, _, htP⟩
  · calc
      Metric.ediam (clusterHull U (a ∪ b)) ≤
          Metric.ediam (clusterHull U a) + Metric.ediam (clusterHull U b) :=
        ediam_clusterHull_union_le hUopen hinter
      _ ≤ (∑ i ∈ a, Metric.ediam (U i)) + ∑ i ∈ b, Metric.ediam (U i) :=
        add_le_add (hP a ha) (hP b hb)
      _ = ∑ i ∈ a ∪ b, Metric.ediam (U i) := by
        have hd : Disjoint a b := by
          change Disjoint (id a) (id b)
          exact P.disjoint ha hb hab
        exact (Finset.sum_union hd).symm
  · exact hP t htP
def SeparatedPartition (U : ℕ → Set E) {s : Finset ℕ}
    (P : Finpartition s) : Prop :=
  ∀ a ∈ P.parts, ∀ b ∈ P.parts, a ≠ b → Disjoint (clusterHull U a) (clusterHull U b)
theorem exists_separated_coarsening {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i)) {s : Finset ℕ} (P : Finpartition s)
    (hP : GoodPartition U P) :
    ∃ Q : Finpartition s, P ≤ Q ∧ GoodPartition U Q ∧ SeparatedPartition U Q := by
  classical
  induction hn : P.parts.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
      by_cases hsep : SeparatedPartition U P
      · exact ⟨P, le_rfl, hP, hsep⟩
      · simp only [SeparatedPartition] at hsep
        push Not at hsep
        obtain ⟨a, ha, b, hb, hab, hinter⟩ := hsep
        have hinter' : (clusterHull U a ∩ clusterHull U b).Nonempty :=
          Set.not_disjoint_iff.mp hinter
        let P' := mergeParts P ha hb hab
        have hcard : P'.parts.card < n := by
          change (mergeParts P ha hb hab).parts.card < n
          rw [← hn]
          have := card_mergeParts P ha hb hab
          omega
        obtain ⟨Q, hP'Q, hQgood, hQsep⟩ :=
          ih P'.parts.card hcard P' (good_mergeParts hUopen hP ha hb hab hinter') rfl
        exact ⟨Q, (le_mergeParts P ha hb hab).trans hP'Q, hQgood, hQsep⟩
theorem good_extendRange {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {n : ℕ} (P : Finpartition (Finset.range n)) (hP : GoodPartition U P) :
    GoodPartition U (P.extendOfLE (Finset.range_mono n.le_succ)) := by
  intro t ht
  rcases P.mem_parts_or_eq_sdiff_of_mem_extendOfLE (Finset.range_mono n.le_succ) ht with
    htP | rfl
  · exact hP t htP
  · have hdiff : Finset.range (n + 1) \ Finset.range n = {n} := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [hdiff, ediam_clusterHull hUopen]
    simp [clusterUnion]
structure HoleStage (U : ℕ → Set E) (n : ℕ) where
  partition : Finpartition (Finset.range n)
  good : GoodPartition U partition
  separated : SeparatedPartition U partition
def initialHoleStage (U : ℕ → Set E) : HoleStage U 0 where
  partition := Finpartition.empty _
  good := by simp [GoodPartition]
  separated := by simp [SeparatedPartition]
noncomputable def nextHoleStage {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {n : ℕ} (S : HoleStage U n) : HoleStage U (n + 1) := by
  let P := S.partition.extendOfLE (Finset.range_mono n.le_succ)
  have hP : GoodPartition U P := good_extendRange hUopen S.partition S.good
  let Q := Classical.choose (exists_separated_coarsening hUopen P hP)
  exact {
    partition := Q
    good := (Classical.choose_spec (exists_separated_coarsening hUopen P hP)).2.1
    separated := (Classical.choose_spec (exists_separated_coarsening hUopen P hP)).2.2 }
noncomputable def holeStages (U : ℕ → Set E)
    (hUopen : ∀ i, IsOpen (U i)) :
    (n : ℕ) → HoleStage U n
  | 0 => initialHoleStage U
  | n + 1 => nextHoleStage hUopen (holeStages U hUopen n)
def mergedHole (U : ℕ → Set E)
    (hUopen : ∀ i, IsOpen (U i)) (i : ℕ) : Set E :=
  ⋃ n, clusterHull U ((holeStages U hUopen n).partition.part i)
end Besicovitch


