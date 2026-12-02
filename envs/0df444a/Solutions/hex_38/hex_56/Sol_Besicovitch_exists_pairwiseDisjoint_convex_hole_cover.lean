-- Prove2me | solution 1 for Besicovitch.exists_pairwiseDisjoint_convex_hole_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:29.528175+00:00
-- url     : https://prove2.me/submissions/672b5c67-443a-4d09-bcca-33885b5c1466

module
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Mathlib.Order.Partition.Finpartition
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
public import Theorems.hex_b0.hex_13.Thm_Besicovitch_convex_openConvexHull
public import Theorems.hex_09.hex_d0.Thm_Besicovitch_isOpen_openConvexHull

section
@[expose] public section
noncomputable section
open Bornology Set
open scoped ENNReal
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem isOpen_clusterHull (U : ℕ → Set E) (s : Finset ℕ) :
    IsOpen (clusterHull U s) :=
  isOpen_openConvexHull _
private theorem convex_clusterHull (U : ℕ → Set E) (s : Finset ℕ) :
    Convex ℝ (clusterHull U s) :=
  convex_openConvexHull _
private theorem clusterHull_mono {U : ℕ → Set E} {s t : Finset ℕ}
    (hst : s ⊆ t) : clusterHull U s ⊆ clusterHull U t := by
  exact interior_mono (convexHull_mono (by
    intro x hx
    simp only [clusterUnion, mem_iUnion] at hx ⊢
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨i, hst hi, hxi⟩))
private theorem extend_le_nextHoleStage {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {n : ℕ} (S : HoleStage U n) :
    S.partition.extendOfLE (Finset.range_mono n.le_succ) ≤
      (nextHoleStage hUopen S).partition := by
  exact (Classical.choose_spec (exists_separated_coarsening hUopen
    (S.partition.extendOfLE (Finset.range_mono n.le_succ))
    (good_extendRange hUopen S.partition S.good))).1
private theorem stage_part_subset_succ {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {n i : ℕ} (hi : i < n) :
    (holeStages U hUopen n).partition.part i ⊆
      (holeStages U hUopen (n + 1)).partition.part i := by
  let P := (holeStages U hUopen n).partition
  let Q := (holeStages U hUopen (n + 1)).partition
  have hiP : i ∈ Finset.range n := Finset.mem_range.mpr hi
  have htP : P.part i ∈ P.parts := P.part_mem.mpr hiP
  have htE : P.part i ∈ (P.extendOfLE (Finset.range_mono n.le_succ)).parts :=
    P.parts_subset_extendOfLE (Finset.range_mono n.le_succ) htP
  have hle : P.extendOfLE (Finset.range_mono n.le_succ) ≤ Q := by
    simpa only [Q, P, holeStages] using
      extend_le_nextHoleStage hUopen (holeStages U hUopen n)
  obtain ⟨t, htQ, hsub⟩ := hle htE
  have hit : i ∈ t := hsub (P.mem_part hiP)
  have hpart : Q.part i = t := Q.part_eq_of_mem htQ hit
  rwa [hpart]
private theorem stage_part_subset_succ_all {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i)) (n i : ℕ) :
    (holeStages U hUopen n).partition.part i ⊆
      (holeStages U hUopen (n + 1)).partition.part i := by
  by_cases hi : i < n
  · exact stage_part_subset_succ hUopen hi
  · have hi' : i ∉ Finset.range n := by simpa only [Finset.mem_range] using hi
    rw [(holeStages U hUopen n).partition.part_eq_empty.mpr hi']
    exact Finset.empty_subset _
private theorem stage_part_mono_all {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {n m : ℕ} (i : ℕ) (hnm : n ≤ m) :
    (holeStages U hUopen n).partition.part i ⊆
      (holeStages U hUopen m).partition.part i := by
  induction m, hnm using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact ih.trans (stage_part_subset_succ_all hUopen m i)
private theorem stage_cluster_mono {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {n m : ℕ} (i : ℕ) (hnm : n ≤ m) :
    clusterHull U ((holeStages U hUopen n).partition.part i) ⊆
      clusterHull U ((holeStages U hUopen m).partition.part i) :=
  clusterHull_mono (stage_part_mono_all hUopen i hnm)
private theorem isOpen_mergedHole {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    (i : ℕ) : IsOpen (mergedHole U hUopen i) := by
  exact isOpen_iUnion fun _ ↦ isOpen_clusterHull _ _
private theorem convex_mergedHole {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    (i : ℕ) : Convex ℝ (mergedHole U hUopen i) := by
  apply (monotone_nat_of_le_succ fun n ↦
    stage_cluster_mono hUopen i n.le_succ).directed_le.convex_iUnion
  exact fun _ ↦ convex_clusterHull _ _
private theorem subset_mergedHole {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    (i : ℕ) : U i ⊆ mergedHole U hUopen i := by
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨i + 1, clusterUnion_subset_clusterHull hUopen _ ?_⟩
  simp only [clusterUnion, mem_iUnion]
  exact ⟨i, (holeStages U hUopen (i + 1)).partition.mem_part (by simp), hx⟩
private theorem stage_part_eq_of_inter {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {n i j : ℕ} (hi : i < n) (hj : j < n)
    (hinter : (clusterHull U ((holeStages U hUopen n).partition.part i) ∩
      clusterHull U ((holeStages U hUopen n).partition.part j)).Nonempty) :
    (holeStages U hUopen n).partition.part i =
      (holeStages U hUopen n).partition.part j := by
  let P := (holeStages U hUopen n).partition
  have hiP : i ∈ Finset.range n := Finset.mem_range.mpr hi
  have hjP : j ∈ Finset.range n := Finset.mem_range.mpr hj
  have hpi : P.part i ∈ P.parts := P.part_mem.mpr hiP
  have hpj : P.part j ∈ P.parts := P.part_mem.mpr hjP
  by_contra hne
  have hd := (holeStages U hUopen n).separated (P.part i) hpi (P.part j) hpj hne
  obtain ⟨x, hxi, hxj⟩ := hinter
  exact Set.disjoint_left.mp hd hxi hxj
private theorem stage_part_eq_mono {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i))
    {n m i j : ℕ} (hi : i < n) (hj : j < n) (hnm : n ≤ m)
    (heq : (holeStages U hUopen n).partition.part i =
      (holeStages U hUopen n).partition.part j) :
    (holeStages U hUopen m).partition.part i =
      (holeStages U hUopen m).partition.part j := by
  let P := (holeStages U hUopen n).partition
  let Q := (holeStages U hUopen m).partition
  have hj_old : j ∈ P.part i := by
    rw [heq]
    exact P.mem_part (Finset.mem_range.mpr hj)
  have hj_new : j ∈ Q.part i := stage_part_mono_all hUopen i hnm hj_old
  have hiQ : i ∈ Finset.range m := Finset.mem_range.mpr (hi.trans_le hnm)
  have hjQ : j ∈ Finset.range m := Finset.mem_range.mpr (hj.trans_le hnm)
  exact ((Q.mem_part_iff_part_eq_part hjQ hiQ).mp hj_new).symm
private theorem mergedHole_eq_of_inter {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i)) {i j : ℕ}
    (hinter : (mergedHole U hUopen i ∩ mergedHole U hUopen j).Nonempty) :
    mergedHole U hUopen i = mergedHole U hUopen j := by
  obtain ⟨x, hxi, hxj⟩ := hinter
  obtain ⟨ni, hxni⟩ := mem_iUnion.mp hxi
  obtain ⟨nj, hxnj⟩ := mem_iUnion.mp hxj
  let N := max (max ni nj) (max (i + 1) (j + 1))
  have hniN : ni ≤ N := by simp [N]
  have hnjN : nj ≤ N := by simp [N]
  have hiN : i < N := by
    have : i + 1 ≤ N := by simp [N]
    omega
  have hjN : j < N := by
    have : j + 1 ≤ N := by simp [N]
    omega
  have hxNi := stage_cluster_mono hUopen i hniN hxni
  have hxNj := stage_cluster_mono hUopen j hnjN hxnj
  have heqN := stage_part_eq_of_inter hUopen hiN hjN ⟨x, hxNi, hxNj⟩
  apply Subset.antisymm
  · intro y hy
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
    let M := max k N
    have hkM : k ≤ M := by simp [M]
    have hNM : N ≤ M := by simp [M]
    have heqM := stage_part_eq_mono hUopen hiN hjN hNM heqN
    apply mem_iUnion.mpr
    refine ⟨M, ?_⟩
    have hyM := stage_cluster_mono hUopen i hkM hyk
    rwa [heqM] at hyM
  · intro y hy
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
    let M := max k N
    have hkM : k ≤ M := by simp [M]
    have hNM : N ≤ M := by simp [M]
    have heqM := stage_part_eq_mono hUopen hiN hjN hNM heqN
    apply mem_iUnion.mpr
    refine ⟨M, ?_⟩
    have hyM := stage_cluster_mono hUopen j hkM hyk
    rwa [← heqM] at hyM
private theorem mergedHole_eq_of_stage_part_eq {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i)) {n i j : ℕ} (hi : i < n) (hj : j < n)
    (heq : (holeStages U hUopen n).partition.part i =
      (holeStages U hUopen n).partition.part j) :
    mergedHole U hUopen i = mergedHole U hUopen j := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    let m := max k n
    have hkm : k ≤ m := by simp [m]
    have hnm : n ≤ m := by simp [m]
    have heqm := stage_part_eq_mono hUopen hi hj hnm heq
    apply mem_iUnion.mpr
    refine ⟨m, ?_⟩
    have hxm := stage_cluster_mono hUopen i hkm hxk
    rwa [heqm] at hxm
  · intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    let m := max k n
    have hkm : k ≤ m := by simp [m]
    have hnm : n ≤ m := by simp [m]
    have heqm := stage_part_eq_mono hUopen hi hj hnm heq
    apply mem_iUnion.mpr
    refine ⟨m, ?_⟩
    have hxm := stage_cluster_mono hUopen j hkm hxk
    rwa [← heqm] at hxm
private theorem ediam_mergedHole_le_fiber {U : ℕ → Set E}
    (hUopen : ∀ i, IsOpen (U i)) (i : ℕ) :
    Metric.ediam (mergedHole U hUopen i) ≤
      ∑' j, if mergedHole U hUopen j = mergedHole U hUopen i
        then Metric.ediam (U j) else 0 := by
  apply Metric.ediam_le
  intro x hx y hy
  obtain ⟨nx, hnx⟩ := mem_iUnion.mp hx
  obtain ⟨ny, hny⟩ := mem_iUnion.mp hy
  let n := max (max nx ny) (i + 1)
  have hnxn : nx ≤ n := by simp [n]
  have hnyn : ny ≤ n := by simp [n]
  have hin : i < n := by
    have : i + 1 ≤ n := by simp [n]
    omega
  let P := (holeStages U hUopen n).partition
  have hpart : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_range.mpr hin)
  calc
    edist x y ≤ Metric.ediam (clusterHull U (P.part i)) :=
      Metric.edist_le_ediam_of_mem (stage_cluster_mono hUopen i hnxn hnx)
        (stage_cluster_mono hUopen i hnyn hny)
    _ ≤ ∑ j ∈ P.part i, Metric.ediam (U j) := (holeStages U hUopen n).good _ hpart
    _ = ∑ j ∈ P.part i, if mergedHole U hUopen j = mergedHole U hUopen i
        then Metric.ediam (U j) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp (P.part_subset i hj)
      have heqpart : P.part j = P.part i := (P.mem_part_iff_part_eq_part
        (Finset.mem_range.mpr hjn) (Finset.mem_range.mpr hin)).mp hj
      have heqholes := mergedHole_eq_of_stage_part_eq hUopen hjn hin heqpart
      simp only [heqholes, if_pos]
    _ ≤ ∑' j, if mergedHole U hUopen j = mergedHole U hUopen i
        then Metric.ediam (U j) else 0 := ENNReal.sum_le_tsum _
omit [NormedSpace ℝ E] in
private theorem tsum_range_ediam_le
    (W : ℕ → Set E) (d : ℕ → ℝ≥0∞)
    (hW : ∀ i, Metric.ediam (W i) ≤ ∑' j, if W j = W i then d j else 0) :
    (∑' V : Set.range W, Metric.ediam (V : Set E)) ≤
      ∑' i, d i := by
  calc
    _ ≤ ∑' V : Set.range W,
        ∑' j, if W j = (V : Set E) then d j else 0 := by
      apply ENNReal.tsum_le_tsum
      rintro ⟨V, i, rfl⟩
      exact hW i
    _ = ∑' j, ∑' V : Set.range W,
        if W j = (V : Set E) then d j else 0 :=
      ENNReal.tsum_comm
    _ = ∑' j, d j := by
      congr 1
      funext j
      let Vj : Set.range W := ⟨W j, mem_range_self j⟩
      rw [tsum_eq_single Vj]
      · simp [Vj]
      · intro V hV
        rw [if_neg]
        intro h
        apply hV
        exact Subtype.ext h.symm
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open scoped ENNReal
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution (U : ℕ → Set E)
    (hUopen : ∀ i, IsOpen (U i))
    (hsum : (∑' i, Metric.ediam (U i)) ≠ ∞) :
    ∃ W : Set (Set E),
      W.Countable ∧ W.PairwiseDisjoint id ∧
        (∀ V : W, IsOpen (V : Set E) ∧
          Convex ℝ (V : Set E) ∧
          IsBounded (V : Set E)) ∧
        (⋃ i, U i) ⊆ ⋃ V : W, (V : Set E) ∧
        (∑' V : W, Metric.ediam (V : Set E)) ≤
          ∑' i, Metric.ediam (U i) := by
  let Wfun : ℕ → Set E := mergedHole U hUopen
  let W : Set (Set E) := Set.range Wfun
  have hdisjoint : W.PairwiseDisjoint id := by
    rintro V ⟨i, rfl⟩ V' ⟨j, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hne (mergedHole_eq_of_inter hUopen ⟨x, hxi, hxj⟩)
  have hproperties : ∀ V : W, IsOpen (V : Set E) ∧
      Convex ℝ (V : Set E) ∧
      IsBounded (V : Set E) := by
    rintro ⟨V, i, rfl⟩
    refine ⟨isOpen_mergedHole hUopen i, convex_mergedHole hUopen i, ?_⟩
    apply Metric.isBounded_iff_ediam_ne_top.mpr
    apply ne_top_of_le_ne_top hsum
    calc
      Metric.ediam (mergedHole U hUopen i) ≤
          ∑' j, if mergedHole U hUopen j = mergedHole U hUopen i
            then Metric.ediam (U j) else 0 := ediam_mergedHole_le_fiber hUopen i
      _ ≤ ∑' j, Metric.ediam (U j) := by
        apply ENNReal.tsum_le_tsum
        intro j
        split_ifs <;> simp
  have hcover : (⋃ i, U i) ⊆ ⋃ V : W, (V : Set E) := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨⟨Wfun i, mem_range_self i⟩, ?_⟩
    exact subset_mergedHole hUopen i hxi
  refine ⟨W, Set.countable_range Wfun, hdisjoint, hproperties, hcover, ?_⟩
  exact tsum_range_ediam_le Wfun (fun i ↦ Metric.ediam (U i))
    (ediam_mergedHole_le_fiber hUopen)
end Besicovitch
