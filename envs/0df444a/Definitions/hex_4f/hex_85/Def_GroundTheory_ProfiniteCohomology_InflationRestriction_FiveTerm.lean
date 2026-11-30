-- Prove2me | Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
-- name    : GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T21:41:45.585927+00:00
-- url     : https://prove2.me/theorems/4f853dd6-b84b-5bec-a6b6-f7b042007fa9
-- title:
--   Five Term
-- statement:
--   Definitions and structural lemmas for Five Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Theorems.hex_a3.hex_8d.Thm_GroundTheory_ProfCoh_cohomologyRes_mem_cohomologyConjInvariants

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
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
section Restriction
noncomputable def cohomologyResInv : cohomology A 1 →ₗ[k] cohomologyConjInvariants A N 1 :=
  (cohomologyRes A N 1).hom.codRestrict _ (cohomologyRes_mem_cohomologyConjInvariants A N)
end Restriction
section Inflation
variable {A N}
end Inflation
section Exactness
variable [CompactSpace G] [TotallyDisconnectedSpace G] (hN : IsClosed (N : Set G))
end Exactness
end GroundTheory.ProfCoh


