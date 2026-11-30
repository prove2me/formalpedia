-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsMapAlong_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:59:56.611399+00:00
-- url     : https://prove2.me/submissions/8c3d8e7a-3064-416f-ad84-cda940fc0cc3

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Theorems.hex_f2.hex_37.Thm_P2M_GroundTheory_ProfCoh_cochainsMapAlong_comp_cochainsComplex__7ee4226fdf6b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.cochainsMapAlong_comp_cochainsComplexι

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
namespace GroundTheory.ProfCoh
theorem _root_.solution : cochainsMapAlong (MonoidHom.id G) continuous_id (𝟙 A) = 𝟙 _ := by
  ext n x : 3
  rfl
end GroundTheory.ProfCoh
