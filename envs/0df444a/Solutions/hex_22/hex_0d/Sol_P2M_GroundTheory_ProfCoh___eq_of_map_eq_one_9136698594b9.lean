-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh___eq_of_map_eq_one_9136698594b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:33:42.176164+00:00
-- url     : https://prove2.me/submissions/815903d6-c6f6-4de9-810b-54bd310de931

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_58.hex_a0.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Descent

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
open CategoryTheory groupCohomology
universe u
variable {k G Q : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable (π : G →ₜ* Q) (hπ : Function.Surjective π) {B : Rep.{u} k Q} {A : Rep.{u} k G}
  [IsDiscreteRep A] [IsDiscreteRep B] (f : Rep.res π.toMonoidHom B ⟶ A)
omit [IsTopologicalGroup G] [IsTopologicalGroup Q] [IsDiscreteRep A] [IsDiscreteRep B]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hf : Function.Surjective f.hom) {g : G} (hg : π g = 1) (a : A) :
    A.ρ g a = a := by
  obtain ⟨b, rfl⟩ := hf a
  rw [← Rep.hom_comm_apply]
  change f.hom (B.ρ (π g) b) = f.hom b
  rw [hg, map_one, Module.End.one_apply]
end GroundTheory.ProfCoh
