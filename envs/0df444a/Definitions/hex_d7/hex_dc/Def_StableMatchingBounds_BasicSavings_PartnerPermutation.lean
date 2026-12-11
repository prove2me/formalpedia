-- Prove2me | Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
-- name    : StableMatchingBounds_BasicSavings_PartnerPermutation
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:04:13.131096+00:00
-- url     : https://prove2.me/theorems/d7dc72e5-377e-55d3-885c-a1d6d3e0c165
-- title:
--   Relative partner permutations
-- statement:
--   Defines partnerPermutation of two stable matchings as a permutation of men via the partner equivalences. It identifies the changed men, composes along successive moves, and restricts to a cycle on the participant set for an outward rotation. The small-cone classifications use these permutations.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PartnerPermutation.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PartnerPermutation.lean#L8-L11, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PartnerPermutation.lean#L13-L19, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PartnerPermutation.lean#L21-L27, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PartnerPermutation.lean#L29-L50
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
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

/-- 実行後の相手を、実行前に持っていた男性への順列。 -/
def partnerPermutation {n : ℕ} {smp : SMP n}
    (M N : smp.StableMatching) : Equiv.Perm smp.Man :=
  N.matching.equiv.trans M.matching.equiv.symm

/-- 順列で指定された男性の実行前の相手は、元の男性の実行後の相手である。 -/
@[simp]
theorem partnerOfMan_partnerPermutation {n : ℕ} {smp : SMP n}
    (M N : smp.StableMatching) (m : smp.Man) :
    M.matching.partnerOfMan (partnerPermutation M N m) =
      N.matching.partnerOfMan m := by
  simp [partnerPermutation, Matching.partnerOfMan]

/-- 中間のマッチングを経由して相手をたどると、両端の順列になる。 -/
theorem partnerPermutation_trans {n : ℕ} {smp : SMP n}
    (M N P : smp.StableMatching) :
    (partnerPermutation N P).trans (partnerPermutation M N) =
      partnerPermutation M P := by
  ext m
  simp [partnerPermutation]

/-- 回転に参加する男性は、その回転を一度実行したときに順列で動く男性と一致する。 -/
theorem IsOutwardSequence.containsMan_iff_partnerPermutation_ne
    {n : ℕ} {smp : SMP n}
    {dir : OutwardDirection} {M N : smp.StableMatching}
    {ρ : Rotation smp} (h : IsOutwardSequence dir M [ρ] N)
    (m : smp.Man) :
    ρ.ContainsMan m ↔ partnerPermutation M N m ≠ m := by
  have hChanged : ρ.ContainsMan m ↔ M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m := by
    cases dir with
    | forward =>
        simpa using (Rotation.IsEliminationSequence.partnerOfMan_ne_iff_exists_containsMan h m).symm
    | backward =>
        have eq_of_nil {A B : smp.StableMatching} (hNil : Rotation.IsUndoSequence A [] B) :
            A = B := by
          cases hNil
          rfl
        cases h with
        | cons τ hTail =>
            obtain rfl := eq_of_nil hTail
            exact (τ.toSMEdge.toRotation_containsMan_iff m).trans ne_comm
  rw [hChanged, ne_comm, ← partnerOfMan_partnerPermutation M N m]
  exact M.matching.equiv.injective.ne_iff

/-- 1回転の実行による相手の置換は、参加する男性全体の上で単一サイクルをなす。 -/
theorem IsOutwardSequence.partnerPermutation_isCycleOn
    {n : ℕ} {smp : SMP n} {dir : OutwardDirection} {M N : smp.StableMatching}
    {ρ : Rotation smp} (h : IsOutwardSequence dir M [ρ] N) :
    (partnerPermutation M N).IsCycleOn {m | ρ.ContainsMan m} := by
  have sameParticipants (τ : Rotation.ExposedRotation smp) :
      {m | τ.toRotation.ContainsMan m} = {m | τ.ContainsMan m} := by
    ext m
    change (∃ w, τ.toSMEdge.IsChangedPair m w) ↔ τ.ContainsMan m
    simp only [τ.toSMEdge_isChangedPair_iff, Rotation.IsRotationPair,
      Rotation.ExposedRotation.ContainsMan]
    exact ⟨fun ⟨w, i, hi, _⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨τ.woman i, i, hi.symm, rfl⟩⟩
  have eq_of_nil {dir : OutwardDirection} {A B : smp.StableMatching}
      (h : IsOutwardSequence dir A [] B) : A = B := by
    cases dir <;> cases h <;> rfl
  cases dir with
  | forward =>
    cases h with
    | cons τ hNil =>
      obtain rfl := eq_of_nil (dir := .forward) hNil
      rw [sameParticipants τ]
      exact τ.eliminate_partnerPermutation_isCycleOn
  | backward =>
    cases h with
    | cons τ hNil =>
      obtain rfl := eq_of_nil (dir := .backward) hNil
      rw [sameParticipants τ]
      exact τ.eliminate_partnerPermutation_isCycleOn.inv

end StableMatchingBounds


