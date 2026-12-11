-- Prove2me | solution 1 for StableMatchingBounds.boundary_lt_iff_prefers
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:54:47.734893+00:00
-- url     : https://prove2.me/submissions/648f6b06-0dea-4396-b9c7-2f6e2894fa33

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

end StableMatchingBounds

open StableMatching StableMatching.SMP

open StableMatchingBounds


theorem solution {n : ℕ} {smp : SMP n}
    (D E : LowerSet (Rotation smp)) (m : smp.Man) :
    boundary D m < boundary E m ↔
      (StableMatching.ofRotationLowerSet D).matching.partnerOfMan m ≺[m]
        (StableMatching.ofRotationLowerSet E).matching.partnerOfMan m := by
  classical
  let cut (A : LowerSet (Rotation smp)) : Set (Rotation smp) :=
    (A : Set (Rotation smp)) ∩ Rotation.manChain m
  let partner (A : LowerSet (Rotation smp)) : smp.Woman :=
    (StableMatching.ofRotationLowerSet A).matching.partnerOfMan m

  have compareOfLe (A B : LowerSet (Rotation smp)) (hAB : A ≤ B) :
      (boundary A m < boundary B m ↔ partner A ≺[m] partner B) ∧
        (partner A ≼[m] partner B) := by
    obtain ⟨rs, hMem, hOrder⟩ := Rotation.exists_linearExtension A B
    have hSeq := Rotation.isEliminationSequence_of_linearExtension A B rs hAB hMem hOrder
    have hPartner : partner A ≼[m] partner B := hSeq.le m
    have hCut : cut A ⊆ cut B := fun _ hρ => ⟨hAB hρ.1, hρ.2⟩
    have hWitness : boundary A m < boundary B m ↔ ∃ ρ ∈ rs, ρ.ContainsMan m := by
      constructor
      · intro hlt
        have hNotSubset : ¬ cut B ⊆ cut A := fun hBA =>
          not_lt_of_ge (Set.ncard_le_ncard hBA) hlt
        obtain ⟨ρ, hρB, hρNotA⟩ := Set.not_subset.mp hNotSubset
        exact ⟨ρ, (hMem ρ).mpr ⟨hρB.1, fun hρA => hρNotA ⟨hρA, hρB.2⟩⟩, hρB.2⟩
      · rintro ⟨ρ, hρ, hMan⟩
        obtain ⟨hρB, hρNotA⟩ := (hMem ρ).mp hρ
        have hStrict : cut A ⊂ cut B :=
          lt_of_le_not_ge hCut (fun hBA => hρNotA (hBA ⟨hρB, hMan⟩).1)
        exact Set.ncard_lt_ncard hStrict
    have hNe := hWitness.trans (hSeq.partnerOfMan_ne_iff_exists_containsMan m).symm
    refine ⟨?_, hPartner⟩
    rw [m.prefers_iff_prefersOrEqual_and_ne]
    exact ⟨fun h => ⟨hPartner, hNe.mp h⟩, fun h => hNe.mpr h.2⟩

  -- 共通部分から比較すると、下方閉集合どうしが比較不能でもよい。
  have compareOfCutSubset (A B : LowerSet (Rotation smp)) (hAB : cut A ⊆ cut B) :
      (boundary A m < boundary B m ↔ partner A ≺[m] partner B) ∧
        (partner A ≼[m] partner B) := by
    have hCut : cut (A ⊓ B) = cut A := by
      ext ρ
      change ((ρ ∈ A ∧ ρ ∈ B) ∧ ρ ∈ Rotation.manChain m) ↔
        (ρ ∈ A ∧ ρ ∈ Rotation.manChain m)
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hAB h).1⟩, h.2⟩⟩
    have hBoundary : boundary (A ⊓ B) m = boundary A m := congrArg Set.ncard hCut
    have hLeft := compareOfLe (A ⊓ B) A inf_le_left
    have hSame : partner (A ⊓ B) = partner A := by
      by_contra hNe
      have hPref := (m.prefers_iff_prefersOrEqual_and_ne
        (partner (A ⊓ B)) (partner A)).mpr ⟨hLeft.2, hNe⟩
      exact (ne_of_lt (hLeft.1.mpr hPref)) hBoundary
    simpa only [hBoundary, hSame] using compareOfLe (A ⊓ B) B inf_le_right

  change boundary D m < boundary E m ↔ partner D ≺[m] partner E
  by_cases hDE : cut D ⊆ cut E
  · exact (compareOfCutSubset D E hDE).1
  · -- 同じ `m`-chain 上の初期区間は包含で比較できる。
    obtain ⟨ρ, hρD, hρNotE⟩ := Set.not_subset.mp hDE
    have hED : cut E ⊆ cut D := by
      intro σ hσE
      rcases Rotation.le_total_of_containsMan m hσE.2 hρD.2 with hσρ | hρσ
      · exact ⟨D.lower hσρ hρD.1, hσE.2⟩
      · exact (hρNotE ⟨E.lower hρσ hσE.1, hρD.2⟩).elim
    exact iff_of_false (not_lt_of_ge (Set.ncard_le_ncard hED))
      ((m.prefersOrEqual_iff_not_prefers (partner E) (partner D)).mp
        (compareOfCutSubset E D hED).2)
