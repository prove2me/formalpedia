-- Prove2me | solution 1 for GroundTheory.ProfCoh.relIndex_ne_zero_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:43:27.44862+00:00
-- url     : https://prove2.me/submissions/17725934-6793-4016-a32a-20123d226fdb

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite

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
namespace GroundTheory.ProfCoh
theorem _root_.solution [CompactSpace G] {V : Subgroup G} (hV : IsOpen (V : Set G))
    (U : Subgroup G) : V.relIndex U ≠ 0 := by
  have := Subgroup.quotient_finite_of_isOpen V hV
  have := Subgroup.finiteIndex_of_finite_quotient (H := V)
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := V) (K := U)
  exact Subgroup.relIndex_ne_zero
end GroundTheory.ProfCoh
