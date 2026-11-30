-- Prove2me | Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
-- name    : GroundTheory_ProfiniteCohomology_ClassFormations_Finite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:28:39.289056+00:00
-- url     : https://prove2.me/theorems/30b5acc6-192d-5f09-9064-e519c1928ea3
-- title:
--   Finite
-- statement:
--   Definitions and structural lemmas for Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Theorems.hex_bd.hex_33.Thm_GroundTheory_ProfCoh_le_quotPreimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
namespace QZ
end QZ
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section InfRes
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) [IsDiscreteRep A] {U V : Subgroup G} (hU : IsOpen (U : Set G))
  (hV : IsOpen (V : Set G)) (hVU : V ≤ U) [(V.subgroupOf U).Normal]
end InfRes
def quotPreimageOpen {U V : OpenSubgroup G} [((V : Subgroup G).subgroupOf U).Normal]
    (hVU : V ≤ U) (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U)) : OpenSubgroup G where
  toSubgroup := quotPreimage (U : Subgroup G) V S
  isOpen' := Subgroup.isOpen_mono (le_quotPreimage (show (V : Subgroup G) ≤ U from hVU) S) V.isOpen
instance normal_subgroupOf_quotPreimageOpen {U V : OpenSubgroup G}
    [((V : Subgroup G).subgroupOf U).Normal] (hVU : V ≤ U)
    (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U)) :
    ((V : Subgroup G).subgroupOf (quotPreimageOpen hVU S : Subgroup G)).Normal :=
  normal_subgroupOf_quotPreimage S
namespace PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
section Subgroup
variable (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U))
end Subgroup
noncomputable def groupFundamentalClass (U V : OpenSubgroup G)
    [((V : Subgroup G).subgroupOf U).Normal] :
    groupCohomology ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants
      ((V : Subgroup G).subgroupOf U)) 2 :=
  (cohomologyToGroupCohomology _ 2).hom (F.fundamentalClass U V)
end PreClassFormation
end GroundTheory.ProfCoh


