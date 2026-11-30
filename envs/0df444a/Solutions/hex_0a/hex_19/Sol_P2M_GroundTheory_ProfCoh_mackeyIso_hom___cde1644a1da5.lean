-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_mackeyIso_hom___cde1644a1da5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:47:44.833935+00:00
-- url     : https://prove2.me/submissions/714f78cd-5b6a-43bf-bd00-26fd87984a43

import Mathlib
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula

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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G) (N : Rep.{u} k U)
variable [Fintype (MackeyDoubleCoset U ι)]
namespace GroundTheory.ProfCoh
theorem _root_.solution (d : MackeyDoubleCoset U ι) :
    (mackeyIso U ι N).hom ≫ biproduct.π (fun d : MackeyDoubleCoset U ι => mackeySummand U ι N d.out) d =
      mackeyProj U ι N d.out := by
  rw [mackeyIso, biproduct.uniqueUpToIso_hom]
  exact biproduct.lift_π _ _
end GroundTheory.ProfCoh
