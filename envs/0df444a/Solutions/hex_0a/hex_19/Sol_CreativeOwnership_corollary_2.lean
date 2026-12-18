-- Prove2me | solution 1 for CreativeOwnership.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:38.563817+00:00
-- url     : https://prove2.me/submissions/de128bb9-0ee8-4b31-b2cc-d9c4259b3537

import Mathlib
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected

open CreativeOwnership

theorem solution (d : ℕ) :
    (∀ (g : Generator (Creation d)) (C A B : Set (Creation d)),
      protectedViolationSet g {A, B} C ⊆ protectedViolationSet g {A ∪ B} C) ∧
    (1 ≤ d → ∃ C A B : Set (Creation d),
      protectedViolationSet (gConv (Creation d)) {A, B} C ⊂
        protectedViolationSet (gConv (Creation d)) {A ∪ B} C) := by
  have part1 : ∀ (g : Generator (Creation d)) (C A B : Set (Creation d)),
      protectedViolationSet g {A, B} C ⊆ protectedViolationSet g {A ∪ B} C := by
    intro g C A B x hx
    simp only [protectedViolationSet, protectedPermissibleSet, Set.mem_diff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      not_and] at hx ⊢
    refine ⟨hx.1, fun _ hU => hx.2 hx.1 ?_ ?_⟩
    · exact g.monotone (Set.diff_subset_diff_right Set.subset_union_left) hU
    · exact g.monotone (Set.diff_subset_diff_right Set.subset_union_right) hU
  refine ⟨part1, fun hd => ?_⟩
  set e : Creation d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with he
  have coord : ∀ t : ℝ, (t • e) (⟨0, hd⟩ : Fin d) = t := by
    intro t; simp [he]
  have ne : ∀ s t : ℝ, s ≠ t → s • e ≠ t • e := by
    intro s t hst h; apply hst; rw [← coord s, ← coord t, h]
  refine ⟨{(0:ℝ) • e, (1:ℝ) • e, (2:ℝ) • e, (3:ℝ) • e}, {(0:ℝ) • e, (2:ℝ) • e},
    {(1:ℝ) • e, (3:ℝ) • e}, ?_⟩
  refine Set.ssubset_iff_subset_ne.mpr ⟨part1 _ _ _ _, fun hEq => ?_⟩
  set x : Creation d := (3/2 : ℝ) • e
  have hseg1 : x ∈ segment ℝ ((1:ℝ) • e) ((3:ℝ) • e) :=
    ⟨3/4, 1/4, by norm_num, by norm_num, by norm_num, by simp only [x, smul_smul, ← add_smul]; norm_num⟩
  have hseg2 : x ∈ segment ℝ ((0:ℝ) • e) ((2:ℝ) • e) :=
    ⟨1/4, 3/4, by norm_num, by norm_num, by norm_num, by simp only [x, smul_smul, ← add_smul]; norm_num⟩
  have hseg3 : x ∈ segment ℝ ((1:ℝ) • e) ((2:ℝ) • e) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by simp only [x, smul_smul, ← add_smul]; norm_num⟩
  have hgC : x ∈ gConv (Creation d) {(0:ℝ) • e, (1:ℝ) • e, (2:ℝ) • e, (3:ℝ) • e} :=
    segment_subset_convexHull (by simp) (by simp) hseg3
  -- x ∈ v^{A ∪ B}: C \ (A ∪ B) = ∅
  have hin : x ∈ protectedViolationSet (gConv (Creation d)) {{(0:ℝ) • e, (2:ℝ) • e} ∪ {(1:ℝ) • e, (3:ℝ) • e}}
      {(0:ℝ) • e, (1:ℝ) • e, (2:ℝ) • e, (3:ℝ) • e} := by
    refine ⟨hgC, fun h => ?_⟩
    have h2 := h.2
    simp only [Set.mem_iInter, Set.mem_singleton_iff, forall_eq] at h2
    have hempty : ({(0:ℝ) • e, (1:ℝ) • e, (2:ℝ) • e, (3:ℝ) • e} : Set (Creation d)) \
        ({(0:ℝ) • e, (2:ℝ) • e} ∪ {(1:ℝ) • e, (3:ℝ) • e}) = ∅ := by
      ext y; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_empty_iff_false, iff_false, not_and, not_or]; tauto
    rw [hempty] at h2
    change x ∈ convexHull ℝ (∅ : Set (Creation d)) at h2
    simp at h2
  rw [← hEq] at hin
  apply hin.2
  refine ⟨hgC, ?_⟩
  simp only [Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  constructor
  · apply segment_subset_convexHull _ _ hseg1
    · refine ⟨by simp, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne _ _ (by norm_num), ne _ _ (by norm_num)⟩
    · refine ⟨by simp, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne _ _ (by norm_num), ne _ _ (by norm_num)⟩
  · apply segment_subset_convexHull _ _ hseg2
    · refine ⟨by simp, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne _ _ (by norm_num), ne _ _ (by norm_num)⟩
    · refine ⟨by simp, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne _ _ (by norm_num), ne _ _ (by norm_num)⟩
