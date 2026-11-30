-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormation.inv_cohomologyCoresLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:36:05.649398+00:00
-- url     : https://prove2.me/submissions/969dbf26-b42a-4c0a-a9a8-7bcbaf788682

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Theorems.hex_69.hex_a9.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyCoresLE_cohomologyResLE
import Theorems.hex_35.hex_be.Thm_GroundTheory_ProfCoh_ClassFormation_cohomologyResLE_surjective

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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.ClassFormation
variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)
namespace GroundTheory.ProfCoh.ClassFormation
theorem _root_.solution (x : H2Open C V) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom x) = F.inv V x := by
  obtain ⟨y, rfl⟩ := F.cohomologyResLE_surjective hVU x
  exact F.toPreClassFormation.inv_cohomologyCoresLE_cohomologyResLE hVU y
end GroundTheory.ProfCoh.ClassFormation
