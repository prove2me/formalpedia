-- Prove2me | solution 1 for StableMatching.SMP.Rotation.lt_iff_forall_eliminationSequence_precedes
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:53:40.212128+00:00
-- url     : https://prove2.me/submissions/f3b2af06-c618-4871-adb3-15bb0e2b9fd7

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
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

end Rotation

end SMP

end StableMatching

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.Rotation


theorem solution {smp : SMP n}
    (ρ σ : Rotation smp) :
    ρ < σ ↔
      ∀ {M N : StableMatching smp} {rs : List (Rotation smp)},
        IsEliminationSequence M rs N →
        ρ ∈ rs → σ ∈ rs → PrecedesIn ρ σ rs := by
  constructor
  · intro hLt M N rs hRun hρ hσ
    have precedes (xs : List (Rotation smp)) :
        ρ ∈ xs → σ ∈ xs → xs.Pairwise (fun a b => ¬ b ≤ a) →
          List.Sublist [ρ, σ] xs := by
      induction xs with
      | nil =>
          intro hρMem
          exact (List.not_mem_nil hρMem).elim
      | cons a xs ih =>
          intro hρMem hσMem hOrder
          obtain ⟨hHeadOrder, hTailOrder⟩ := List.pairwise_cons.mp hOrder
          rcases List.mem_cons.mp hρMem with hρHead | hρTail
          · subst a
            have hσTail := (List.mem_cons.mp hσMem).resolve_left hLt.ne.symm
            exact (List.singleton_sublist.mpr hσTail).cons_cons ρ
          · rcases List.mem_cons.mp hσMem with hσHead | hσTail
            · subst a
              exact (hHeadOrder ρ hρTail hLt.le).elim
            · exact (ih hρTail hσTail hTailOrder).cons a
    exact precedes rs hρ hσ hRun.linearExtension.2.2
  · intro hPrecedes
    by_contra hNotLt
    have hInsert : (LowerSet.Iic σ : Set (Rotation smp)) =
        insert σ (LowerSet.Iio σ : Set (Rotation smp)) := by
      apply Set.ext
      intro a
      rw [Set.mem_insert_iff]
      change a ≤ σ ↔ a = σ ∨ a < σ
      exact le_iff_eq_or_lt
    obtain ⟨τ, hM, hEliminate, hLabel⟩ :=
      ExposedRotation.exists_of_lowerSet_insert (LowerSet.Iio σ) (LowerSet.Iic σ) σ
        (lt_irrefl σ) hInsert
    obtain ⟨rs, hMem, hOrder⟩ := exists_linearExtension (LowerSet.Iic σ) ⊤
    have hTail := isEliminationSequence_of_linearExtension (LowerSet.Iic σ) ⊤ rs le_top hMem hOrder
    rw [← hEliminate] at hTail
    have hRun : IsEliminationSequence τ.M (σ :: rs)
        (StableMatching.ofRotationLowerSet (⊤ : LowerSet (Rotation smp))) := by
      rw [← hLabel]
      exact IsEliminationSequence.cons τ hTail
    have hρMem : ρ ∈ σ :: rs := by
      apply (hRun.linearExtension.2.1 ρ).mpr
      refine ⟨?_, ?_⟩
      · simpa only [StableMatching.toRotationLowerSet_ofRotationLowerSet] using
          (LowerSet.mem_top : ρ ∈ (⊤ : LowerSet (Rotation smp)))
      · simpa only [hM, StableMatching.toRotationLowerSet_ofRotationLowerSet] using
          (mt LowerSet.mem_Iio_iff.mp hNotLt : ρ ∉ LowerSet.Iio σ)
    have hBefore : List.Sublist [ρ, σ] (σ :: rs) :=
      hPrecedes hRun hρMem List.mem_cons_self
    have hSingleton : List.Sublist [σ] rs := hBefore.tail
    have hσTail := List.singleton_sublist.mp hSingleton
    exact ((hMem σ).mp hσTail).2 (LowerSet.mem_Iic_iff.mpr le_rfl)
