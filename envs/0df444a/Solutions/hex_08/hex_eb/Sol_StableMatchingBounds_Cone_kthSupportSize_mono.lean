-- Prove2me | solution 1 for StableMatchingBounds.Cone.kthSupportSize_mono
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:51:50.119764+00:00
-- url     : https://prove2.me/submissions/f2880306-1d6b-4e7b-9961-2ea7c34de5d3

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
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
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_24.hex_11.Thm_StableMatchingBounds_Cone_kthSupport_subset_of_le

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP

open StableMatchingBounds


theorem solution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    Monotone (Cone.kthSupportSize D dir m) := by
  intro i j hij
  cases hT : Cone.kthSupport D dir m j with
  | none => simp [Cone.kthSupportSize, hT]
  | some T =>
    have hExists : ∃ S, Cone.kthSupport D dir m i = some S := by
      cases i with
      | zero => exact ⟨{m}, rfl⟩
      | succ i =>
        cases j with
        | zero => exact (Nat.not_succ_le_zero _ hij).elim
        | succ j =>
          change (Cone.kthPrincipal D dir m (j + 1)).map Cone.support = some T at hT
          obtain ⟨L, hL, _⟩ := Option.map_eq_some_iff.mp hT
          unfold Cone.kthPrincipal at hL
          obtain ⟨σ, hσ, _⟩ := Option.map_eq_some_iff.mp hL
          change (OutwardRotation.manChainList D dir m)[j]? = some σ at hσ
          obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hσ
          have hi : i < (OutwardRotation.manChainList D dir m).length :=
            lt_of_le_of_lt (Nat.le_of_succ_le_succ hij) hj
          let ρ := (OutwardRotation.manChainList D dir m)[i]'hi
          have hρ : OutwardRotation.kthForMan D dir m (i + 1) = some ρ :=
            List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
          exact ⟨(Cone.principal ρ.val).support, by
            simp [Cone.kthSupport, Cone.kthPrincipal, hρ]⟩
    obtain ⟨S, hS⟩ := hExists
    simpa [Cone.kthSupportSize, hS, hT] using
      Set.encard_mono (Cone.kthSupport_subset_of_le D dir m hij hS hT)
