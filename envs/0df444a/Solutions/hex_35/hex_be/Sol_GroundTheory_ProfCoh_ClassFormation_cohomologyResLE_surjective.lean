-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormation.cohomologyResLE_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:33:28.499346+00:00
-- url     : https://prove2.me/submissions/a0caa744-0352-46cf-86ad-0c110f783007

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Theorems.hex_ae.hex_88.Thm_GroundTheory_ProfCoh_QZ_exists_nsmul_eq
import Theorems.hex_3b.hex_0f.Thm_GroundTheory_ProfCoh_PreClassFormation_cohomologyResLE_eq_of_inv
import Theorems.hex_78.hex_e9.Thm_GroundTheory_ProfCoh_ClassFormation_exists_inv_eq
import Theorems.hex_df.hex_da.Thm_GroundTheory_ProfCoh_ClassFormation_inv_injective
import Theorems.hex_22.hex_55.Thm_GroundTheory_ProfCoh_relIndex_ne_zero_of_isOpen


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
include F
namespace GroundTheory.ProfCoh.ClassFormation
theorem _root_.solution :
    Function.Surjective (cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom := by
  intro x
  obtain ⟨q, hq⟩ := QZ.exists_nsmul_eq (relIndex_ne_zero_of_isOpen V.isOpen (U : Subgroup G))
    (F.inv V x)
  obtain ⟨y, rfl⟩ := F.exists_inv_eq U q
  exact ⟨y, F.toPreClassFormation.cohomologyResLE_eq_of_inv hVU (F.inv_injective V) hq⟩
end GroundTheory.ProfCoh.ClassFormation
