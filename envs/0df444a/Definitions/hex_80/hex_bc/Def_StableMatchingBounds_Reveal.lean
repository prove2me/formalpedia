-- Prove2me | Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
-- name    : StableMatchingBounds_Reveal
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:09:29.647111+00:00
-- url     : https://prove2.me/theorems/80bc4ada-526a-52f4-8e77-a107c4e12343
-- title:
--   Reveal priorities, histories, and candidate boundary values
-- statement:
--   Defines priority vectors and RevealedBefore by strict comparison of priorities. candidateBoundaries consists of the values attainable among downsets agreeing with the observed earlier boundary coordinates, and candidateCount is its cardinality. The current boundary is always a candidate, and the history image lemma identifies the candidate set with the image of revealHistory.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal.lean#L8-L9, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal.lean#L12-L15, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal.lean#L18-L23, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal.lean#L26-L29
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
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

/-- 各男性に割り当てる reveal の優先度。値が小さい男性から公開する。 -/
abbrev RevealPriority {n : ℕ} (smp : SMP n) := smp.Man → ℝ

/-- 優先度 `U` に従って、男性 `v` の境界が男性 `m` の境界より先に公開される。 -/
def RevealPriority.RevealedBefore {n : ℕ} {smp : SMP n}
    (U : RevealPriority smp) (v m : smp.Man) : Prop :=
  U v < U m

/-- `m` より先に公開された境界と整合する、`m` の境界の候補値。 -/
def candidateBoundaries {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) : Set ℕ :=
  {t | ∃ E : LowerSet (Rotation smp),
    boundaryVector E m = t ∧
      ∀ v : smp.Man, U.RevealedBefore v m → boundaryVector E v = boundaryVector D v}

/-- 原稿の `N_m(D, U)`。 -/
noncomputable def candidateCount {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) : ℕ :=
  (candidateBoundaries D U m).ncard

/-- 真の境界は候補に含まれる。 -/
theorem boundary_mem_candidateBoundaries {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    boundaryVector D m ∈ candidateBoundaries D U m :=
  ⟨D, rfl, fun _ _ => rfl⟩

/-- 候補数は正である。 -/
theorem candidateCount_pos {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    0 < candidateCount D U m := by
  have hFinite : (candidateBoundaries D U m).Finite := by
    apply (Set.finite_range (fun E : LowerSet (Rotation smp) => boundaryVector E m)).subset
    rintro t ⟨E, hBoundary, _⟩
    exact ⟨E, hBoundary⟩
  exact (Set.ncard_pos hFinite).mpr ⟨boundaryVector D m, boundary_mem_candidateBoundaries D U m⟩

/-- 男性 `m` の境界を公開する直前までに公開された境界。 -/
noncomputable def revealHistory {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    {v : smp.Man // U.RevealedBefore v m} → ℕ :=
  fun v => boundaryVector D v.1

/-- 候補値は、同じ公開履歴を持つ下方閉集合での境界値全体である。 -/
theorem candidateBoundaries_eq_image_of_revealHistory {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    candidateBoundaries D U m =
      (fun E : LowerSet (Rotation smp) => boundaryVector E m) ''
        {E | revealHistory E U m = revealHistory D U m} := by
  ext t
  constructor
  · rintro ⟨E, hValue, hAgrees⟩
    refine ⟨E, ?_, hValue⟩
    change revealHistory E U m = revealHistory D U m
    funext v
    exact hAgrees v.1 v.2
  · rintro ⟨E, hHistory, hValue⟩
    change revealHistory E U m = revealHistory D U m at hHistory
    exact ⟨E, hValue, fun v hv => congrFun hHistory ⟨v, hv⟩⟩

end StableMatchingBounds


