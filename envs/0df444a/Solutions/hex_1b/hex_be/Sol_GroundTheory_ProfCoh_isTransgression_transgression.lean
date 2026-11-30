-- Prove2me | solution 1 for GroundTheory.ProfCoh.isTransgression_transgression
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:43:43.642567+00:00
-- url     : https://prove2.me/submissions/64587341-7cda-4574-92f8-1530b71c337b

import Mathlib
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression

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
variable [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hN : IsClosed (N : Set G))
    (h : cohomologyConjInvariants A N 1) : IsTransgression A N h (transgression A N hN h) :=
  Classical.choose_spec (exists_isTransgression A N hN h.1 h.2)
end GroundTheory.ProfCoh
