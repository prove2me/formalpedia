-- Prove2me | Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
-- name    : StableMatchingBounds_Cone_Execution
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:03:11.933021+00:00
-- url     : https://prove2.me/theorems/97f9d1dc-e092-5a23-9b4a-63f7015d5ba2
-- title:
--   Executing cones in either outward direction
-- statement:
--   Defines IsOutwardSequence using elimination in the forward direction and its inverse operation in the backward direction. Provides existence and execution of linear extensions of cones, preservation of partner images for sets containing all participants, and partner change when a man participates.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Execution.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Execution.lean#L9-L15, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Execution.lean#L18-L74, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Execution.lean#L77-L85, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Execution.lean#L88-L96
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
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
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- `rs` が指定した方向で `M` から `N` へ進む合法な実行列であること。 -/
def IsOutwardSequence {n : ℕ} {smp : SMP n} (dir : OutwardDirection)
    (M : smp.StableMatching) (rs : List (Rotation smp))
    (N : smp.StableMatching) : Prop :=
  match dir with
  | .forward => Rotation.IsEliminationSequence M rs N
  | .backward => Rotation.IsUndoSequence M rs N

/-- cone の線形拡張は、その方向で実行後の下方閉集合までの合法な列を与える。 -/
theorem Cone.isOutwardSequence_of_linearExtension
    {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (K : Cone D dir) (rs : List (OutwardRotation D dir))
    (hMem : ∀ ρ : OutwardRotation D dir, ρ ∈ rs ↔ ρ ∈ K)
    (hOrder : rs.Pairwise (fun ρ σ => ¬ σ ≤ ρ)) :
    IsOutwardSequence dir (StableMatching.ofRotationLowerSet D)
      (rs.map OutwardRotation.toRotation)
      (StableMatching.ofRotationLowerSet K.targetLowerSet) := by
  have hMappedMem (ρ : Rotation smp) :
      ρ ∈ rs.map OutwardRotation.toRotation ↔ ρ ∈ K.toRotationSet := by
    rw [List.mem_map]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ, (hMem τ).mp hτ, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ, (hMem τ).mpr hτ, rfl⟩
  cases dir with
  | forward =>
    have hOutside (ρ : Rotation smp) (hρ : ρ ∈ K.toRotationSet) : ρ ∉ D := by
      obtain ⟨τ, _, rfl⟩ := hρ
      exact (show ForwardRotation D from τ).property
    have hSubset : D ≤ K.targetLowerSet := fun _ hρ => Or.inl hρ
    have hDifference (ρ : Rotation smp) :
        ρ ∈ rs.map OutwardRotation.toRotation ↔ ρ ∈ K.targetLowerSet ∧ ρ ∉ D := by
      rw [hMappedMem]
      change ρ ∈ K.toRotationSet ↔ (ρ ∈ D ∨ ρ ∈ K.toRotationSet) ∧ ρ ∉ D
      exact ⟨fun hρ => ⟨Or.inr hρ, hOutside ρ hρ⟩, fun hρ => hρ.1.resolve_left hρ.2⟩
    have hMappedOrder :
        (rs.map OutwardRotation.toRotation).Pairwise (fun ρ σ => ¬ σ ≤ ρ) := by
      rw [List.pairwise_map]
      exact hOrder.imp (fun {ρ σ} h hLe => h ((OutwardRotation.forward_le_iff σ ρ).mpr hLe))
    exact Rotation.isEliminationSequence_of_linearExtension
      D K.targetLowerSet _ hSubset hDifference hMappedOrder
  | backward =>
    have hInside (ρ : Rotation smp) (hρ : ρ ∈ K.toRotationSet) : ρ ∈ D := by
      obtain ⟨τ, _, rfl⟩ := hρ
      exact (OrderDual.ofDual (show BackwardRotation D from τ)).property
    have hSubset : K.targetLowerSet ≤ D := fun _ hρ => hρ.1
    have hDifference (ρ : Rotation smp) :
        ρ ∈ (rs.map OutwardRotation.toRotation).reverse ↔
          ρ ∈ D ∧ ρ ∉ K.targetLowerSet := by
      rw [List.mem_reverse, hMappedMem]
      change ρ ∈ K.toRotationSet ↔ ρ ∈ D ∧ ¬ (ρ ∈ D ∧ ρ ∉ K.toRotationSet)
      constructor
      · intro hρ
        exact ⟨hInside ρ hρ, fun hTarget => hTarget.2 hρ⟩
      · rintro ⟨hρ, hNotTarget⟩
        by_contra hNotCone
        exact hNotTarget ⟨hρ, hNotCone⟩
    have hReverseOrder :
        (rs.map OutwardRotation.toRotation).reverse.Pairwise (fun ρ σ => ¬ σ ≤ ρ) := by
      rw [List.pairwise_reverse, List.pairwise_map]
      exact hOrder.imp (fun {ρ σ} h hLe => h ((OutwardRotation.backward_le_iff σ ρ).mpr hLe))
    have hElimination := Rotation.isEliminationSequence_of_linearExtension
      K.targetLowerSet D _ hSubset hDifference hReverseOrder
    simpa only [IsOutwardSequence, List.reverse_reverse] using hElimination.reverse_isUndoSequence

/-- 実行に参加する男性をすべて含む集合では、相手の集合が保存される。 -/
theorem IsOutwardSequence.image_partnerOfMan_eq {n : ℕ} {smp : SMP n}
    {dir : OutwardDirection} {M N : smp.StableMatching} {rs : List (Rotation smp)}
    (h : IsOutwardSequence dir M rs N) (S : Set smp.Man)
    (hS : ∀ ρ ∈ rs, ∀ m : smp.Man, ρ.ContainsMan m → m ∈ S) :
    M.matching.partnerOfMan '' S = N.matching.partnerOfMan '' S := by
  cases dir
  · exact Rotation.IsEliminationSequence.image_partnerOfMan_eq h S hS
  · exact Rotation.IsUndoSequence.image_partnerOfMan_eq h S hS

/-- 同じ方向の実行中に別れた相手とは、その後の実行で再び組まない。 -/
theorem IsOutwardSequence.partnerOfMan_ne_of_changed {n : ℕ} {smp : SMP n}
    {dir : OutwardDirection} {M N P : smp.StableMatching} {rs ts : List (Rotation smp)}
    (h₁ : IsOutwardSequence dir M rs N) (h₂ : IsOutwardSequence dir N ts P)
    (m : smp.Man) (hChanged : M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m) :
    M.matching.partnerOfMan m ≠ P.matching.partnerOfMan m := by
  cases dir
  · exact Rotation.IsEliminationSequence.partnerOfMan_ne_of_changed h₁ h₂ m hChanged
  · exact Rotation.IsUndoSequence.partnerOfMan_ne_of_changed h₁ h₂ m hChanged

/-- 任意の cone の回転を、その方向の線形拡張として列挙できる。 -/
theorem Cone.exists_linearExtension {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection} (K : Cone D dir) :
    ∃ rs : List (OutwardRotation D dir),
      (∀ ρ : OutwardRotation D dir, ρ ∈ rs ↔ ρ ∈ K) ∧
      rs.Pairwise (fun ρ σ => ¬ σ ≤ ρ) := by
  classical
  let Rotations := {ρ : OutwardRotation D dir // ρ ∈ K}
  letI : Fintype (LinearExtension Rotations) := Fintype.ofFinite Rotations
  let sorted := (Finset.univ : Finset (LinearExtension Rotations)).sort (· ≤ ·)
  let rotationOf (a : LinearExtension Rotations) : OutwardRotation D dir :=
    (show Rotations from a).val
  refine ⟨sorted.map rotationOf, ?_, ?_⟩
  · intro ρ
    constructor
    · intro hρ
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hρ
      exact (show Rotations from a).property
    · intro hρ
      let a : LinearExtension Rotations := (⟨ρ, hρ⟩ : Rotations)
      have ha : a ∈ sorted := by simp [sorted]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · have hSorted : sorted.Pairwise (· < ·) :=
      (Finset.sortedLT_sort (Finset.univ : Finset (LinearExtension Rotations))).pairwise
    apply List.pairwise_map.mpr
    apply hSorted.imp
    intro a b hab hba
    have hba' : (show Rotations from b) ≤ (show Rotations from a) := hba
    exact (not_le_of_gt hab) ((toLinearExtension (α := Rotations)).monotone hba')

end StableMatchingBounds


