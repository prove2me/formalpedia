-- Prove2me | solution 1 for StableMatchingBounds.Cone.kthSupport_subset_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:51:08.713466+00:00
-- url     : https://prove2.me/submissions/64262cf6-6156-46a1-b330-7ad8e4ca4397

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

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP

open StableMatchingBounds


theorem solution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {i j : ℕ} {S T : Set smp.Man}
    (hij : i ≤ j)
    (hS : Cone.kthSupport D dir m i = some S)
    (hT : Cone.kthSupport D dir m j = some T) :
    S ⊆ T := by
  cases i with
  | zero =>
    change some ({m} : Set smp.Man) = some S at hS
    cases hS
    cases j with
    | zero =>
      change some ({m} : Set smp.Man) = some T at hT
      cases hT
      exact Set.Subset.rfl
    | succ j =>
      change (Cone.kthPrincipal D dir m (j + 1)).map Cone.support = some T at hT
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hT
      unfold Cone.kthPrincipal at hL
      obtain ⟨ρ, _, rfl⟩ := Option.map_eq_some_iff.mp hL
      exact Set.singleton_subset_iff.mpr ⟨ρ.val, le_rfl, ρ.property⟩
  | succ i =>
    cases j with
    | zero => exact (Nat.not_succ_le_zero _ hij).elim
    | succ j =>
      change (Cone.kthPrincipal D dir m (i + 1)).map Cone.support = some S at hS
      change (Cone.kthPrincipal D dir m (j + 1)).map Cone.support = some T at hT
      obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hS
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hT
      exact Cone.support_mono (Cone.kthPrincipal_le_of_le D dir m hij hK hL)
