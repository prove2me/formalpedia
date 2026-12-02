-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupPairing_evalPairing_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:06:18.027554+00:00
-- url     : https://prove2.me/submissions/fdde1fd8-6d56-4bbd-8fae-b26e16325ff4

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
import Theorems.hex_04.hex_2c.Thm_GroundTheory_ProfCoh_cupPairing_cohomologyMap
import Theorems.hex_8a.hex_a9.Thm_GroundTheory_ProfCoh_tensorHom_evalPairing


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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (D : Rep.{u} k G) [IsDiscreteRep D] {n m r s : ℕ} (h : r + s = m) (t : cohomology D m →+ ZMod n)
namespace GroundTheory.ProfCoh
theorem _root_.solution {A B : Rep.{u} k G} [IsDiscreteRep A]
    [IsDiscreteRep B] [IsDiscreteRep (dualRep D A)] [IsDiscreteRep (dualRep D B)] (f : A ⟶ B)
    (x : cohomology A r) (y : cohomology (dualRep D B) s) :
    cupPairing (evalPairing D B) h (cohomologyMap f r x) y =
      cupPairing (evalPairing D A) h x (cohomologyMap (dualMap D f) s y) := by
  have hy : y = cohomologyMap (𝟙 (dualRep D B)) s y := by rw [cohomologyMap_id]; rfl
  have hx : x = cohomologyMap (𝟙 A) r x := by rw [cohomologyMap_id]; rfl
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  rw [cupPairing_cohomologyMap, cupPairing_cohomologyMap, tensorHom_evalPairing]
end GroundTheory.ProfCoh
