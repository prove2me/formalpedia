-- Prove2me | solution 1 for StableMatchingBounds.candidateCount_le_one_add_maxUnrevealedDepth
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:58:28.793765+00:00
-- url     : https://prove2.me/submissions/c545f8bc-bebc-4817-9d33-04b4fbd5305f

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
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
import Theorems.hex_5e.hex_2e.Thm_StableMatchingBounds_Cone_isUnrevealedAtDepth_iff_le_maxUnrevealedDepth
import Theorems.hex_88.hex_64.Thm_StableMatchingBounds_Cone_partnerOfMan_ne_of_boundary_gap
import Theorems.hex_e2.hex_90.Thm_StableMatchingBounds_OutwardRotation_exists_kthForMan_of_boundary_gap
import Theorems.hex_89.hex_36.Thm_StableMatchingBounds_boundary_eq_iff_partnerOfMan_eq

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp)
    (m : smp.Man) (hU : Function.Injective U) :
    candidateCount D U m ≤
      1 + Cone.maxUnrevealedDepth D .backward U m +
        Cone.maxUnrevealedDepth D .forward U m := by
  have gap_le_depth (E : LowerSet (Rotation smp))
      (hAgree : ∀ v : smp.Man, U.RevealedBefore v m → boundaryVector E v = boundaryVector D v)
      (dir : OutwardDirection) :
      dir.boundaryGap D E m ≤ Cone.maxUnrevealedDepth D dir U m := by
    cases hGap : dir.boundaryGap D E m with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk : 0 < k + 1 := Nat.zero_lt_succ k
      have hLe : k + 1 ≤ dir.boundaryGap D E m := hGap.ge
      obtain ⟨ρ, hρ, _⟩ := OutwardRotation.exists_kthForMan_of_boundary_gap D E dir m hk hLe
      let S := (Cone.principal ρ.val).support
      have hS : Cone.kthSupport D dir m (k + 1) = some S := by
        simp [Cone.kthSupport, Cone.kthPrincipal, hρ, S]
      apply (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir U m (k + 1)).mp
      refine ⟨S, hS, ?_⟩
      intro v hv
      have hDistinct : U m ≠ U v :=
        fun hEq => hv.2 (Set.mem_singleton_iff.mpr (hU hEq.symm))
      apply lt_of_le_of_ne ?_ hDistinct
      apply le_of_not_gt
      intro hBefore
      have hPartnerEq := (boundary_eq_iff_partnerOfMan_eq E D v).mp (hAgree v hBefore)
      exact (Cone.partnerOfMan_ne_of_boundary_gap D E dir m hk hLe hS v hv.1) hPartnerEq
  let L := Cone.maxUnrevealedDepth D .backward U m
  let R := Cone.maxUnrevealedDepth D .forward U m
  have hSubset :
      candidateBoundaries D U m ⊆ (Finset.Icc (boundary D m - L) (boundary D m + R) : Set ℕ) := by
    rintro t ⟨E, hValue, hAgree⟩
    change boundary E m = t at hValue
    subst t
    have hBackward : boundary D m - boundary E m ≤ L := gap_le_depth E hAgree .backward
    have hForward : boundary E m - boundary D m ≤ R := gap_le_depth E hAgree .forward
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hCount := Set.ncard_le_ncard hSubset
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hCount
  change (candidateBoundaries D U m).ncard ≤ 1 + L + R
  exact hCount.trans (by omega)
