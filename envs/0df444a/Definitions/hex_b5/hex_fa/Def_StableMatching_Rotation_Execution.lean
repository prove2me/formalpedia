-- Prove2me | Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
-- name    : StableMatching_Rotation_Execution
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:02:26.146146+00:00
-- url     : https://prove2.me/theorems/b5fa5685-552d-5843-a340-d2b822be5568
-- title:
--   Executing and undoing rotation sequences
-- statement:
--   Defines valid elimination and undo sequences, shows reversal gives an undo sequence, and relates elimination to linear extensions of differences of downsets. Provides the partner-change and partner-image invariants and the PrecedesIn relation. These make the sequential parts of Theorem 2.10 available alongside the representation.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Execution.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Execution.lean#L51-L66, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Execution.lean#L91-L138, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Execution.lean#L140-L180, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Execution.lean#L211-L237, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Execution.lean#L239-L250
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Theorem 2.10 (corresponding result or component), PDF page 11, https://arxiv.org/pdf/2611.06604v1#page=11; Lemma 2.16 (corresponding result or component), PDF page 13, https://arxiv.org/pdf/2611.06604v1#page=13

import Mathlib
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

/-- `rs` が安定マッチング `M` から `N` への合法な回転除去列であること。 -/
inductive IsEliminationSequence {smp : SMP n} :
    StableMatching smp → List (Rotation smp) → StableMatching smp → Prop where
  | nil (M : StableMatching smp) :
      IsEliminationSequence M [] M
  | cons {rs : List (Rotation smp)} {N : StableMatching smp}
      (τ : ExposedRotation smp)
      (hTail : IsEliminationSequence τ.eliminate rs N) :
      IsEliminationSequence τ.M (τ.toRotation :: rs) N

/-- `rs` が `M` から `N` への合法な回転除去の取り消し列であること。 -/
inductive IsUndoSequence {smp : SMP n} :
    StableMatching smp → List (Rotation smp) → StableMatching smp → Prop where
  | nil (M : StableMatching smp) :
      IsUndoSequence M [] M
  | cons {rs : List (Rotation smp)} {N : StableMatching smp}
      (τ : ExposedRotation smp)
      (hTail : IsUndoSequence τ.M rs N) :
      IsUndoSequence τ.eliminate (τ.toRotation :: rs) N

/-- 合法な回転除去列を逆順に取り消すと、元の安定マッチングに戻る。 -/
theorem IsEliminationSequence.reverse_isUndoSequence {smp : SMP n}
    {M N : StableMatching smp} {rs : List (Rotation smp)}
    (h : IsEliminationSequence M rs N) :
    IsUndoSequence N rs.reverse M := by
  have appendUndo {A B C : StableMatching smp} {xs ys : List (Rotation smp)}
      (hPrefix : IsUndoSequence A xs B) (hSuffix : IsUndoSequence B ys C) :
      IsUndoSequence A (xs ++ ys) C := by
    revert hSuffix
    induction hPrefix with
    | nil _ =>
        intro hSuffix
        exact hSuffix
    | cons τ _ ih =>
        intro hSuffix
        exact IsUndoSequence.cons τ (ih hSuffix)
  induction h with
  | nil M =>
      exact IsUndoSequence.nil M
  | cons τ _ ih =>
      rw [List.reverse_cons]
      exact appendUndo ih (IsUndoSequence.cons τ (IsUndoSequence.nil τ.M))

/-- 下方閉集合への回転の1要素追加は、対応する露出回転の除去として実現できる。 -/
theorem ExposedRotation.exists_of_lowerSet_insert {smp : SMP n}
    (D D' : LowerSet (Rotation smp)) (ρ : Rotation smp)
    (hρ : ρ ∉ D)
    (hInsert : (D' : Set (Rotation smp)) = insert ρ (D : Set (Rotation smp))) :
    ∃ τ : ExposedRotation smp,
      τ.M = StableMatching.ofRotationLowerSet D ∧
      τ.eliminate = StableMatching.ofRotationLowerSet D' ∧
      τ.toRotation = ρ := by
  obtain ⟨e, hSource, hTarget, hLabel⟩ := SMEdge.exists_of_lowerSet_insert D D' ρ hρ hInsert
  obtain ⟨τ, hM, hEliminate⟩ := ExposedRotation.exists_exposedRotation e
  refine ⟨τ, hM.trans hSource, hEliminate.trans hTarget, ?_⟩
  have hEquivalent : τ.toSMEdge.Equivalent e := by
    intro m w
    simp only [SMEdge.IsChangedPair, ExposedRotation.toSMEdge, hM, hEliminate]
  exact ((SMEdge.toRotation_eq_iff τ.toSMEdge e).mpr hEquivalent).trans hLabel

/-- 線形拡張の接頭部分を基準の下方閉集合に加えても、下方閉集合になる。 -/
theorem isLowerSet_union_take_of_linearExtension {smp : SMP n}
    (D D' : LowerSet (Rotation smp)) (rs : List (Rotation smp))
    (hMem : ∀ ρ : Rotation smp, ρ ∈ rs ↔ ρ ∈ D' ∧ ρ ∉ D)
    (hOrder : rs.Pairwise (fun ρ σ => ¬ σ ≤ ρ)) (k : ℕ) :
    IsLowerSet ((D : Set (Rotation smp)) ∪ {ρ | ρ ∈ rs.take k}) := by
  intro ρ σ hσρ hρ
  change ρ ∈ D ∨ ρ ∈ rs.take k at hρ
  change σ ∈ D ∨ σ ∈ rs.take k
  rcases hρ with hρInD | hρTake
  · exact Or.inl (D.lower hσρ hρInD)
  · have hρD' := ((hMem ρ).mp ((List.take_sublist k rs).subset hρTake)).1
    have hσD' := D'.lower hσρ hρD'
    by_cases hσD : σ ∈ D
    · exact Or.inl hσD
    · have hσList := (hMem σ).mpr ⟨hσD', hσD⟩
      rw [← List.take_append_drop k rs, List.mem_append] at hσList
      rcases hσList with hσTake | hσDrop
      · exact Or.inr hσTake
      · have hSplitOrder := hOrder
        rw [← List.take_append_drop k rs] at hSplitOrder
        exact False.elim ((List.pairwise_append.mp hSplitOrder).2.2 ρ hρTake σ hσDrop hσρ)

/-- 下方閉集合の差の線形拡張は、対応する安定マッチング間の合法な回転除去列である。 -/
theorem isEliminationSequence_of_linearExtension {smp : SMP n}
    (D D' : LowerSet (Rotation smp)) (rs : List (Rotation smp))
    (hSubset : D ≤ D')
    (hMem : ∀ ρ : Rotation smp, ρ ∈ rs ↔ ρ ∈ D' ∧ ρ ∉ D)
    (hOrder : rs.Pairwise (fun ρ σ => ¬ σ ≤ ρ)) :
    IsEliminationSequence
      (StableMatching.ofRotationLowerSet D) rs
      (StableMatching.ofRotationLowerSet D') := by
  induction rs generalizing D with
  | nil =>
      have hEq : D = D' := by
        apply le_antisymm hSubset
        intro ρ hρD'
        by_contra hρNotInD
        exact List.not_mem_nil ((hMem ρ).mpr ⟨hρD', hρNotInD⟩)
      rw [hEq]
      exact IsEliminationSequence.nil _
  | cons ρ rs ih =>
      have hρ := (hMem ρ).mp List.mem_cons_self
      have hLower : IsLowerSet (insert ρ (D : Set (Rotation smp))) := by
        have hPrefix := isLowerSet_union_take_of_linearExtension D D' (ρ :: rs) hMem hOrder 1
        change IsLowerSet ((D : Set (Rotation smp)) ∪ {σ | σ ∈ [ρ]}) at hPrefix
        simpa only [List.mem_singleton, Set.setOf_eq_eq_singleton, Set.union_singleton] using hPrefix
      let E : LowerSet (Rotation smp) := ⟨insert ρ (D : Set (Rotation smp)), hLower⟩
      have hESubset : E ≤ D' := by
        intro σ hσ
        change σ ∈ insert ρ (D : Set (Rotation smp)) at hσ
        rcases Set.mem_insert_iff.mp hσ with rfl | hσD
        · exact hρ.1
        · exact hSubset hσD
      have hConsOrder := List.pairwise_cons.mp hOrder
      have hTailMem : ∀ σ : Rotation smp, σ ∈ rs ↔ σ ∈ D' ∧ σ ∉ E := by
        intro σ
        change σ ∈ rs ↔ σ ∈ D' ∧ σ ∉ insert ρ (D : Set (Rotation smp))
        rw [Set.mem_insert_iff, not_or]
        constructor
        · intro hσ
          have hσDiff := (hMem σ).mp (List.mem_cons_of_mem ρ hσ)
          exact ⟨hσDiff.1, fun hEq => hConsOrder.1 σ hσ (le_of_eq hEq), hσDiff.2⟩
        · rintro ⟨hσD', hNe, hσNotInD⟩
          exact (List.mem_cons.mp ((hMem σ).mpr ⟨hσD', hσNotInD⟩)).resolve_left hNe
      obtain ⟨τ, hSource, hEliminate, hLabel⟩ :=
        ExposedRotation.exists_of_lowerSet_insert D E ρ hρ.2 rfl
      have hTail := ih E hESubset hTailMem hConsOrder.2
      rw [← hEliminate] at hTail
      rw [← hSource, ← hLabel]
      exact IsEliminationSequence.cons τ hTail

/-- 合法な回転除去列は、両端の下方閉集合の差の線形拡張である。 -/
theorem IsEliminationSequence.linearExtension {smp : SMP n}
    {M N : StableMatching smp} {rs : List (Rotation smp)}
    (h : IsEliminationSequence M rs N) :
    M.toRotationLowerSet ≤ N.toRotationLowerSet ∧
      (∀ ρ : Rotation smp, ρ ∈ rs ↔
        ρ ∈ N.toRotationLowerSet ∧ ρ ∉ M.toRotationLowerSet) ∧
      rs.Pairwise (fun ρ σ => ¬ σ ≤ ρ) := by
  induction h with
  | nil M =>
      refine ⟨le_rfl, ?_, List.Pairwise.nil⟩
      intro ρ
      simp
  | cons τ _ ih =>
      obtain ⟨hTailSubset, hTailMem, hTailOrder⟩ := ih
      have hStepSubset : τ.M.toRotationLowerSet ≤ τ.eliminate.toRotationLowerSet :=
        stableMatchingOrderIsoLowerSet.monotone τ.covBy_eliminate.le
      have hStepMem (ρ : Rotation smp) :
          (ρ ∈ τ.eliminate.toRotationLowerSet ∧ ρ ∉ τ.M.toRotationLowerSet) ↔
            ρ = τ.toRotation := by
        change ρ ∈ (τ.toSMEdge.target.toRotationLowerSet : Set (Rotation smp)) \
          (τ.toSMEdge.source.toRotationLowerSet : Set (Rotation smp)) ↔
            ρ = τ.toSMEdge.toRotation
        rw [τ.toSMEdge.toRotationLowerSet_target_diff_source, Set.mem_singleton_iff]
      have hHead := (hStepMem τ.toRotation).mpr rfl
      refine ⟨hStepSubset.trans hTailSubset, ?_, ?_⟩
      · intro ρ
        rw [List.mem_cons]
        constructor
        · rintro (rfl | hInTail)
          · exact ⟨hTailSubset hHead.1, hHead.2⟩
          · obtain ⟨hInN, hNotInStep⟩ := (hTailMem ρ).mp hInTail
            exact ⟨hInN, fun hInM => hNotInStep (hStepSubset hInM)⟩
        · rintro ⟨hInN, hNotInM⟩
          by_cases hInStep : ρ ∈ τ.eliminate.toRotationLowerSet
          · exact Or.inl ((hStepMem ρ).mp ⟨hInStep, hNotInM⟩)
          · exact Or.inr ((hTailMem ρ).mpr ⟨hInN, hInStep⟩)
      · rw [List.pairwise_cons]
        refine ⟨?_, hTailOrder⟩
        intro ρ hInTail hLe
        exact ((hTailMem ρ).mp hInTail).2 (τ.eliminate.toRotationLowerSet.lower hLe hHead.1)

/-- 合法な回転除去列の始点は終点以下である。 -/
theorem IsEliminationSequence.le {smp : SMP n}
    {M N : StableMatching smp} {rs : List (Rotation smp)}
    (h : IsEliminationSequence M rs N) :
    M ≤ N :=
  (stableMatchingOrderIsoLowerSet (smp := smp)).le_iff_le.mp h.linearExtension.1

/-- 合法な回転除去の取り消し列の終点は始点以下である。 -/
theorem IsUndoSequence.le {smp : SMP n}
    {M N : StableMatching smp} {rs : List (Rotation smp)}
    (h : IsUndoSequence M rs N) :
    N ≤ M := by
  induction h with
  | nil _ => exact le_rfl
  | cons τ _ ih => exact ih.trans τ.covBy_eliminate.le

/-- 回転除去で相手が変わった男性は、その後の除去で元の相手に戻らない。 -/
theorem IsEliminationSequence.partnerOfMan_ne_of_changed {smp : SMP n}
    {M N P : StableMatching smp} {rs ts : List (Rotation smp)}
    (h₁ : IsEliminationSequence M rs N)
    (h₂ : IsEliminationSequence N ts P) (m : smp.Man)
    (hChanged : M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m) :
    M.matching.partnerOfMan m ≠ P.matching.partnerOfMan m := by
  intro hReturn
  apply hChanged
  apply m.prefersOrEqual_antisymm
  · exact h₁.le m
  · simpa only [← hReturn] using h₂.le m

/-- 合法な除去列の始点と終点で男性の相手が異なることと、その男性が参加する回転が列にあることは同値。 -/
theorem IsEliminationSequence.partnerOfMan_ne_iff_exists_containsMan
    {smp : SMP n} {M N : StableMatching smp} {rs : List (Rotation smp)}
    (h : IsEliminationSequence M rs N) (m : smp.Man) :
    M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m ↔
      ∃ ρ ∈ rs, ρ.ContainsMan m := by
  classical
  induction h with
  | nil M => simp
  | cons τ hTail ih =>
    have hStep : τ.toRotation.ContainsMan m ↔
        τ.M.matching.partnerOfMan m ≠ τ.eliminate.matching.partnerOfMan m :=
      τ.toSMEdge.toRotation_containsMan_iff m
    by_cases hContains : τ.toRotation.ContainsMan m
    · have hHead := IsEliminationSequence.cons τ (IsEliminationSequence.nil τ.eliminate)
      exact ⟨fun _ => ⟨τ.toRotation, List.mem_cons_self, hContains⟩,
        fun _ => hHead.partnerOfMan_ne_of_changed hTail m (hStep.mp hContains)⟩
    · have hSame : τ.M.matching.partnerOfMan m = τ.eliminate.matching.partnerOfMan m :=
        not_ne_iff.mp (mt hStep.mpr hContains)
      rw [hSame, ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨ρ, hρ, hMan⟩
        exact ⟨ρ, Or.inr hρ, hMan⟩
      · rintro ⟨ρ, rfl | hρ, hMan⟩
        · exact (hContains hMan).elim
        · exact ⟨ρ, hρ, hMan⟩

/-- 回転除去の取り消しで相手が変わった男性は、その後の取り消しで元の相手に戻らない。 -/
theorem IsUndoSequence.partnerOfMan_ne_of_changed {smp : SMP n}
    {M N P : StableMatching smp} {rs ts : List (Rotation smp)}
    (h₁ : IsUndoSequence M rs N)
    (h₂ : IsUndoSequence N ts P) (m : smp.Man)
    (hChanged : M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m) :
    M.matching.partnerOfMan m ≠ P.matching.partnerOfMan m := by
  intro hReturn
  apply hChanged
  apply m.prefersOrEqual_antisymm
  · simpa only [← hReturn] using h₂.le m
  · exact h₁.le m

/-- 男性集合の内部だけで回転を除去すると、その集合の相手全体は保存される。 -/
theorem IsEliminationSequence.image_partnerOfMan_eq {smp : SMP n}
    {M N : StableMatching smp} {rs : List (Rotation smp)}
    (h : IsEliminationSequence M rs N) (S : Set smp.Man)
    (hS : ∀ ρ ∈ rs, ∀ m : smp.Man, ρ.ContainsMan m → m ∈ S) :
    M.matching.partnerOfMan '' S = N.matching.partnerOfMan '' S := by
  apply Matching.image_partnerOfMan_eq_of_eqOn_compl S
  intro m hm
  change m ∉ S at hm
  revert hS
  induction h with
  | nil _ =>
      intro _
      rfl
  | cons τ _ ih =>
      intro hS
      have hStep : τ.M.matching.partnerOfMan m = τ.eliminate.matching.partnerOfMan m := by
        by_contra hChanged
        exact hm (hS τ.toRotation List.mem_cons_self m
          ((τ.toSMEdge.toRotation_containsMan_iff m).mpr hChanged))
      exact hStep.trans (ih (fun ρ hMem => hS ρ (List.mem_cons_of_mem _ hMem)))

/-- 男性集合の内部だけで回転除去を取り消すと、その集合の相手全体は保存される。 -/
theorem IsUndoSequence.image_partnerOfMan_eq {smp : SMP n}
    {M N : StableMatching smp} {rs : List (Rotation smp)}
    (h : IsUndoSequence M rs N) (S : Set smp.Man)
    (hS : ∀ ρ ∈ rs, ∀ m : smp.Man, ρ.ContainsMan m → m ∈ S) :
    M.matching.partnerOfMan '' S = N.matching.partnerOfMan '' S := by
  revert hS
  induction h with
  | nil _ =>
      intro _
      rfl
  | cons τ _ ih =>
      intro hS
      have hOne : IsEliminationSequence τ.M [τ.toRotation] τ.eliminate :=
        IsEliminationSequence.cons τ (IsEliminationSequence.nil τ.eliminate)
      have hStep := hOne.image_partnerOfMan_eq S (by
        intro ρ hρ
        rw [List.mem_singleton] at hρ
        subst ρ
        exact hS τ.toRotation List.mem_cons_self)
      exact hStep.symm.trans (ih (fun ρ hMem => hS ρ (List.mem_cons_of_mem _ hMem)))

/-- 二つの下方閉集合の差を列挙する回転の線形拡張が存在する。 -/
theorem exists_linearExtension {smp : SMP n}
    (D D' : LowerSet (Rotation smp)) :
    ∃ rs : List (Rotation smp),
      (∀ ρ : Rotation smp, ρ ∈ rs ↔ ρ ∈ D' ∧ ρ ∉ D) ∧
      rs.Pairwise (fun ρ σ => ¬ σ ≤ ρ) := by
  classical
  let Remaining := {ρ : Rotation smp // ρ ∈ D' ∧ ρ ∉ D}
  letI : Fintype (LinearExtension Remaining) := Fintype.ofFinite Remaining
  let sorted : List (LinearExtension Remaining) :=
    (Finset.univ : Finset (LinearExtension Remaining)).sort (· ≤ ·)
  let rotationOf (a : LinearExtension Remaining) : Rotation smp :=
    (show Remaining from a).1
  refine ⟨sorted.map rotationOf, ?_, ?_⟩
  · intro ρ
    constructor
    · intro hρ
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hρ
      exact (show Remaining from a).2
    · intro hρ
      let a : LinearExtension Remaining := (⟨ρ, hρ⟩ : Remaining)
      have ha : a ∈ sorted := by simp [sorted]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · have hSorted : sorted.Pairwise (· < ·) :=
      (Finset.sortedLT_sort (Finset.univ : Finset (LinearExtension Remaining))).pairwise
    apply List.pairwise_map.mpr
    apply hSorted.imp
    intro a b hab hba
    have hba' : (show Remaining from b) ≤ (show Remaining from a) := hba
    exact (not_le_of_gt hab) ((toLinearExtension (α := Remaining)).monotone hba')

/-- 比較可能な二つの下方閉集合で男性の相手が異なるのは、その差に本人が参加する回転があるときに限る。 -/
theorem partnerOfMan_ne_iff_exists_mem_diff {smp : SMP n}
    {D E : LowerSet (Rotation smp)} (hle : D ≤ E) (m : smp.Man) :
    (StableMatching.ofRotationLowerSet D).matching.partnerOfMan m ≠
      (StableMatching.ofRotationLowerSet E).matching.partnerOfMan m ↔
      ∃ ρ : Rotation smp, (ρ ∈ E ∧ ρ ∉ D) ∧ ρ.ContainsMan m := by
  obtain ⟨rs, hMem, hOrder⟩ := exists_linearExtension D E
  have hRun := isEliminationSequence_of_linearExtension D E rs hle hMem hOrder
  simpa only [hMem] using hRun.partnerOfMan_ne_iff_exists_containsMan m

/-- 回転 `ρ` がリスト `rs` の中で `σ` より前に現れること。 -/
def PrecedesIn {smp : SMP n} (ρ σ : Rotation smp)
    (rs : List (Rotation smp)) : Prop :=
  List.Sublist [ρ, σ] rs

end Rotation

end SMP

end StableMatching


