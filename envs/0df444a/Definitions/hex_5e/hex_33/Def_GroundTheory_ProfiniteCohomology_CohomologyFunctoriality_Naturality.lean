-- Prove2me | Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
-- name    : GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:32:58.582606+00:00
-- url     : https://prove2.me/theorems/5e33d38e-ee8f-491a-a9c6-85b7e6eeb19f
-- title:
--   Naturality
-- statement:
--   Definitions and structural lemmas for Naturality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/Naturality.lean

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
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
section Identity
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
end Identity
section Comparison
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
end Comparison
section Restriction
variable (A : Rep.{u} k G) [IsDiscreteRep A]
end Restriction
section Inflation
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
instance isDiscreteRep_quotientToInvariantsFunctor_obj :
    IsDiscreteRep ((Rep.quotientToInvariantsFunctor k N).obj A) :=
  isDiscreteRep_quotientToInvariants_of_normal A N
end Inflation
end GroundTheory.ProfCoh


