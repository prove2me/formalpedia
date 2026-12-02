-- Prove2me | solution 1 for GroundTheory.ProfCoh.dualLineEquiv_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:37.53077+00:00
-- url     : https://prove2.me/submissions/e2c88983-4321-47d1-9280-f326f6978fcb

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_96.hex_79.Thm_GroundTheory_ProfCoh_dualLineMap_comm
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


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
open Representation MulAction
open scoped TensorProduct
universe u
noncomputable section
variable {k G : Type u} [Field k] [Group G] (T M : Rep.{u} k G)
variable (hT : Module.finrank k T = 1)
namespace GroundTheory.ProfCoh
theorem _root_.solution [Module.Finite k M] (g : G) (f : M →ₗ[k] T) :
    dualLineEquiv T M hT ((dualRep T M).ρ g f) = (homRep T M).ρ.dual g (dualLineEquiv T M hT f) :=
  dualLineMap_comm T M hT g f
end GroundTheory.ProfCoh
