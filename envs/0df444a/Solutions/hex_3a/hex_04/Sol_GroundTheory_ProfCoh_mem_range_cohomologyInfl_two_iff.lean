-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_range_cohomologyInfl_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:42:25.172358+00:00
-- url     : https://prove2.me/submissions/a075a02b-372d-4f6b-968a-e5eee5600625

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_cb.hex_db.Thm_GroundTheory_ProfCoh_compactSpace_of_isOpen
import Theorems.hex_77.hex_0f.Thm_GroundTheory_ProfCoh_isZero_H1_subgroupOf
import Theorems.hex_21.hex_4a.Thm_GroundTheory_ProfCoh_cohomologyInfl_comp_cohomologyRes
import Theorems.hex_45.hex_a0.Thm_GroundTheory_ProfCoh_cohomologyResLE_apply_eq_zero_iff
import Theorems.hex_e2.hex_86.Thm_GroundTheory_ProfCoh_isOpen_subgroupOf
import Theorems.hex_a5.hex_6b.Thm_GroundTheory_ProfCoh_range_cohomologyInfl_eq_ker_cohomologyRes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) [IsDiscreteRep A] {U V : Subgroup G} (hU : IsOpen (U : Set G))
  (hV : IsOpen (V : Set G)) (hVU : V ≤ U) [(V.subgroupOf U).Normal]
include hU hV
namespace GroundTheory.ProfCoh
theorem _root_.solution (h1 : IsZero (cohomology (Rep.res V.subtype A) 1))
    (x : cohomology (Rep.res U.subtype A) 2) :
    (∃ y, (cohomologyInfl (Rep.res U.subtype A) (V.subgroupOf U) 2).hom y = x) ↔
      (cohomologyResLE A hVU 2).hom x = 0 := by
  rw [cohomologyResLE_apply_eq_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← ModuleCat.comp_apply, cohomologyInfl_comp_cohomologyRes _ _ 1]
    rfl
  · intro hx
    have := compactSpace_of_isOpen hU
    have hx' : x ∈ LinearMap.ker (cohomologyRes (Rep.res U.subtype A) (V.subgroupOf U) 2).hom := hx
    rw [← range_cohomologyInfl_eq_ker_cohomologyRes
      (Subgroup.isClosed_of_isOpen _ (isOpen_subgroupOf hV U)) two_ne_zero fun i hi hi2 => by
        obtain rfl : i = 1 := by omega
        exact isZero_H1_subgroupOf A hVU h1] at hx'
    exact hx'
end GroundTheory.ProfCoh
