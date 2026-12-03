-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_transition_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:01:08.603355+00:00
-- url     : https://prove2.me/submissions/0009b882-7cf3-43ad-99bb-7638e5a10e84

import Mathlib
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit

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
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (U : OpenNormalSubgroup G)
    (y : groupCohomology (A.quotientToInvariants (U : Subgroup G)) n)
    (hy : (inflation A U n).hom y = 0) :
    ∃ (V : OpenNormalSubgroup G) (h : V ≤ U), (transition A h n).hom y = 0 := by
  obtain ⟨V, f, hf⟩ := exists_homologyMap_map_eq_zero_of_cocone (inflationCochainsCocone A) n
    (inflationCochainsCocone_surj A _) (inflationCochainsCocone_inj A n) (Opposite.op U) y hy
  exact ⟨V.unop, leOfHom f.unop, hf⟩
end GroundTheory.ProfCoh
