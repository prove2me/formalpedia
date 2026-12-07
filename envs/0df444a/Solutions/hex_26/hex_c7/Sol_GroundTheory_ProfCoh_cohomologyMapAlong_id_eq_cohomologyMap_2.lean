-- Prove2me | solution 2 for GroundTheory.ProfCoh.cohomologyMapAlong_id_eq_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:48.007498+00:00
-- url     : https://prove2.me/submissions/a04696c1-33be-48f6-be63-ab07324caf17

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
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
theorem solution (f : A ⟶ B) (n : ℕ) :
    cohomologyMapAlong (MonoidHom.id G) continuous_id f n = cohomologyMap f n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
