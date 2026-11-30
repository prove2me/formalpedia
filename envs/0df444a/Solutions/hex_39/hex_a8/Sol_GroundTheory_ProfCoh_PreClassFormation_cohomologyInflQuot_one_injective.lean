-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.cohomologyInflQuot_one_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:04:22.307649+00:00
-- url     : https://prove2.me/submissions/fa849344-c47c-49b7-bdf7-c23cb196720b

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_c9.hex_08.Thm_GroundTheory_ProfCoh_cohomologyInflQuot_eq
import Theorems.hex_a8.hex_f4.Thm_GroundTheory_ProfCoh_cohomologyInfl_one_injective
import Theorems.hex_14.hex_8a.Thm_GroundTheory_ProfCoh_isIso_cohomologyMapAlong_quotPreimageEquiv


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
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
variable (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U))
omit [CompactSpace G] [TotallyDisconnectedSpace G] F
include hVU
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution : Function.Injective (cohomologyInflQuot C S 1).hom := by
  rw [cohomologyInflQuot_eq C (show (V : Subgroup G) ≤ U from hVU) S 1, ModuleCat.hom_comp]
  have := isIso_cohomologyMapAlong_quotPreimageEquiv C V.isOpen
    (show (V : Subgroup G) ≤ U from hVU) S 1
  exact (cohomologyInfl_one_injective _ _).comp ((ModuleCat.mono_iff_injective _).1 inferInstance)
end GroundTheory.ProfCoh.PreClassFormation
