-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_id_eq_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:14.701985+00:00
-- url     : https://prove2.me/submissions/7567e2fb-cd06-42cd-9ce9-18b359c8046a

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Theorems.hex_c6.hex_c5.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id_eq_cochainsMap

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
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : A ⟶ B) (n : ℕ) :
    cohomologyMapAlong (MonoidHom.id G) continuous_id f n = cohomologyMap f n := by
  rw [cohomologyMapAlong, cochainsMapAlong_id_eq_cochainsMap]
  rfl
end GroundTheory.ProfCoh
