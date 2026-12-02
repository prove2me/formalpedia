-- Prove2me | solution 1 for GroundTheory.ProfCoh.range_averageMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:49:17.826296+00:00
-- url     : https://prove2.me/submissions/2514072d-41a6-4a00-b6b5-172133b73e9e

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants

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
variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)
namespace GroundTheory.ProfCoh
theorem _root_.solution [Invertible (Fintype.card G : k)] :
    LinearMap.range ρ.averageMap = ρ.invariants := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ρ.averageMap_invariant v
  · intro v hv
    exact ⟨v, ρ.averageMap_id v hv⟩
end GroundTheory.ProfCoh
