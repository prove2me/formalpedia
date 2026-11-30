-- Prove2me | Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
-- name    : GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T06:02:01.651795+00:00
-- url     : https://prove2.me/theorems/d8ef388f-1c80-4041-b943-7f8586402aa1
-- title:
--   Of Nat Rel Index Sup Antitone
-- statement:
--   Definitions and structural lemmas for Of Nat Rel Index Sup Antitone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean

import Mathlib
import Definitions.hex_02.hex_a0.Def_GroundTheory_ProfiniteCohomology_OpenNormal
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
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
open Topology
variable {G : Type*} [Group G]
variable [TopologicalSpace G]
noncomputable def superIndex (H : Subgroup G) : Supernatural :=
  ⨆ U : OpenNormalSubgroup G, Supernatural.ofNat (H ⊔ (U : Subgroup G)).index
noncomputable def superRelIndex (K H : Subgroup G) : Supernatural :=
  superIndex (K.subgroupOf H)
variable [IsTopologicalGroup G] [CompactSpace G]
instance OpenNormalSubgroup.finiteIndex (U : OpenNormalSubgroup G) :
    (U : Subgroup G).FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient
end GroundTheory.ProfCoh


