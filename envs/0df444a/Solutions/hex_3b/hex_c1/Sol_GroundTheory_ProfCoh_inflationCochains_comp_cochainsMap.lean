-- Prove2me | solution 1 for GroundTheory.ProfCoh.inflationCochains_comp_cochainsMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:34:26.770578+00:00
-- url     : https://prove2.me/submissions/7d402d16-2a1c-4a02-a981-41a35b42955f

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (U : OpenNormalSubgroup G) {p q n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution {A A' : Rep.{u} k G} [IsDiscreteRep A]
    [IsDiscreteRep A'] (f : A ⟶ A') :
    inflationCochains A U ≫ cochainsMap f =
      groupCohomology.cochainsMap (MonoidHom.id _)
        ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).map f) ≫ inflationCochains A' U := by
  ext n x : 3
  rfl
end GroundTheory.ProfCoh
