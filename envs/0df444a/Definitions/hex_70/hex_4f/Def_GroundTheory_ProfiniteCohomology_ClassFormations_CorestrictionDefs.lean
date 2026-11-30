-- Prove2me | Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
-- name    : GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:07:39.567215+00:00
-- url     : https://prove2.me/theorems/704fa084-116d-5b4a-b99f-9d8cb4c967c0
-- title:
--   Corestriction Defs
-- statement:
--   Definitions and structural lemmas for Corestriction Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/CorestrictionDefs.lean

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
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
section SubgroupOf
variable {U V : Subgroup G} (h : V ≤ U) (A : Rep.{u} k G)
def resSubgroupOfInvHom :
    Rep.res (Subgroup.subgroupOfEquivOfLe h).toMonoidHom (Rep.res V.subtype A) ⟶
      Rep.res (V.subgroupOf U).subtype (Rep.res U.subtype A) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
variable [IsDiscreteRep A]
end SubgroupOf
abbrev openSubgroupOf (U V : OpenSubgroup G) : OpenSubgroup (U : Subgroup G) where
  toSubgroup := (V : Subgroup G).subgroupOf U
  isOpen' := V.isOpen.preimage continuous_subtype_val
variable [CompactSpace G] (C : Rep.{u} k G) [IsDiscreteRep C]
noncomputable def cohomologyCoresLE {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomology (Rep.res (V : Subgroup G).subtype C) n ⟶
      cohomology (Rep.res (U : Subgroup G).subtype C) n :=
  cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from h)).toMonoidHom
      (continuous_subgroupOfEquivOfLe _) (resSubgroupOfInvHom _ C) n ≫
    cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype C) n
end GroundTheory.ProfCoh


