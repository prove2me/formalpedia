-- Prove2me | solution 2 for GroundTheory.ProfCoh.cochainsMapAlong_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:38.718429+00:00
-- url     : https://prove2.me/submissions/a0ead6b9-3df4-4dfb-9e2d-67c262f1d450

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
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
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)
theorem solution : cochainsMapAlong (MonoidHom.id G) continuous_id (𝟙 A) = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
