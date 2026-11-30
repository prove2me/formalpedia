-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyRes_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:49:38.763225+00:00
-- url     : https://prove2.me/submissions/78cc11fc-6d80-4a02-a2a7-ff84df0a2c99

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.cohomologyMapAlong_comp

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution {A' : Rep.{u} k G} [IsDiscreteRep A'] (g : A ⟶ A')
    (S : Subgroup G) (n : ℕ) :
    cohomologyMapAlong (MonoidHom.id G) continuous_id g n ≫ cohomologyRes A' S n =
      cohomologyRes A S n ≫
        cohomologyMapAlong (MonoidHom.id S) continuous_id ((Rep.resFunctor S.subtype).map g) n := by
  rw [cohomologyRes, cohomologyRes, ← cohomologyMapAlong_comp, ← cohomologyMapAlong_comp]
  rfl
end GroundTheory.ProfCoh
