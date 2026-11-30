-- Prove2me | Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
-- name    : GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T21:28:40.31112+00:00
-- url     : https://prove2.me/theorems/b2080ab8-5a28-5f28-8b71-a4aeac97023d
-- title:
--   Corestriction
-- statement:
--   Definitions and structural lemmas for Corestriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Corestriction.lean

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Theorems.hex_61.hex_fc.Thm_GroundTheory_ProfCoh_discreteTopology_quot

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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace QZ
end QZ
namespace PreClassFormation
variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)
end PreClassFormation
namespace ClassFormation
variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)
end ClassFormation
section Quot
variable {U V : Subgroup G} [(V.subgroupOf U).Normal]
abbrev quotOpenSubgroup (hV : IsOpen (V : Set G)) (S : Subgroup (U ⧸ V.subgroupOf U)) :
    OpenSubgroup (U ⧸ V.subgroupOf U) where
  toSubgroup := S
  isOpen' := @isOpen_discrete _ _ (discreteTopology_quot hV) _
instance compactSpace_quotientGroup {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    (N : Subgroup H) : CompactSpace (H ⧸ N) :=
  Quotient.compactSpace
end Quot
namespace ClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G] {C : Rep.{u} k G} [IsDiscreteRep C]
  (F : ClassFormation C) {U V : OpenSubgroup G} (hVU : V ≤ U)
  [((V : Subgroup G).subgroupOf U).Normal]
end ClassFormation
namespace ClassFormationAt
variable [CompactSpace G] {P : Set Nat.Primes} {C : Rep.{u} k G} [IsDiscreteRep C]
  (F : ClassFormationAt P C) {U V : OpenSubgroup G} (hVU : V ≤ U)
end ClassFormationAt
end GroundTheory.ProfCoh


