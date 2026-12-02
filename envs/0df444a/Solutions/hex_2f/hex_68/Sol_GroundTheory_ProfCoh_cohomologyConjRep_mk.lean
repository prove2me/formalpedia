-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyConjRep_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:49.616572+00:00
-- url     : https://prove2.me/submissions/8ad7e3dd-d10f-4a65-9d47-a36614a87ed3

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction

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
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace N]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (g : G) (x : cohomology (Rep.res N.subtype A) n) :
    cohomologyConjRep A N n (g : G ⧸ N) x = (cohomologyConj A N n g).hom x := by
  change (cohomologyConj A N n (g : G ⧸ N).out).hom x = _
  rw [cohomologyConj_eq_of_mk_eq A N n (QuotientGroup.out_eq' (g : G ⧸ N))]
end GroundTheory.ProfCoh
