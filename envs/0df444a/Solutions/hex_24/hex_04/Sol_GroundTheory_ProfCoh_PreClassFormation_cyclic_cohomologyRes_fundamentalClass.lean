-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.cyclic_cohomologyRes_fundamentalClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:53.415638+00:00
-- url     : https://prove2.me/submissions/792c66b1-12f4-4009-83ea-82cdb5868e22

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_7c.hex_89.Thm_GroundTheory_ProfCoh_QZ_cyclic_of_injective
import Theorems.hex_22.hex_55.Thm_GroundTheory_ProfCoh_relIndex_ne_zero_of_isOpen
import Theorems.hex_83.hex_fc.Thm_GroundTheory_ProfCoh_PreClassFormation_cohomologyInflQuot_two_injective
import Theorems.hex_79.hex_d1.Thm_GroundTheory_ProfCoh_PreClassFormation_resLE_cohomologyInflQuot
import Theorems.hex_f6.hex_aa.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyInflQuot_cohomologyRes_fundamentalClass
import Theorems.hex_f0.hex_39.Thm_GroundTheory_ProfCoh_PreClassFormation_resLE_eq_zero_iff
import Theorems.hex_bd.hex_33.Thm_GroundTheory_ProfCoh_le_quotPreimage
import Theorems.hex_f0.hex_6e.Thm_GroundTheory_ProfCoh_relIndex_quotPreimage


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
include hVU
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution (hinj : ∀ W : OpenSubgroup G, Function.Injective (F.inv W))
    (hex : ∃ x : H2Open C U, F.inv U x = QZ.mk (1 / ((V : Subgroup G).relIndex U : ℚ))) :
    addOrderOf ((cohomologyRes ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants
        ((V : Subgroup G).subgroupOf U)) S 2).hom (F.fundamentalClass U V)) = Nat.card S ∧
      ∀ y, ∃ m : ℤ, y = m • (cohomologyRes ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants
        ((V : Subgroup G).subgroupOf U)) S 2).hom (F.fundamentalClass U V) := by
  have hVW : V ≤ quotPreimageOpen hVU S :=
    le_quotPreimage (show (V : Subgroup G) ≤ U from hVU) S
  have hcard : (V : Subgroup G).relIndex (quotPreimageOpen hVU S : Subgroup G) = Nat.card S :=
    relIndex_quotPreimage S
  refine QZ.cyclic_of_injective (cohomologyInflQuot C S 2).hom.toAddMonoidHom
    (F.cohomologyInflQuot_two_injective hVU S) (F.inv (quotPreimageOpen hVU S))
    (hinj _) (hcard ▸ Nat.pos_of_ne_zero (relIndex_ne_zero_of_isOpen V.isOpen _)) (fun y => ?_) _ ?_
  · rw [← hcard]
    exact (F.resLE_eq_zero_iff hVW (hinj V) _).1 (F.resLE_cohomologyInflQuot hVU S y)
  · change F.inv (quotPreimageOpen hVU S) ((cohomologyInflQuot C S 2).hom _) = _
    rw [F.inv_cohomologyInflQuot_cohomologyRes_fundamentalClass hVU S (hinj V) hex, hcard]
end GroundTheory.ProfCoh.PreClassFormation
