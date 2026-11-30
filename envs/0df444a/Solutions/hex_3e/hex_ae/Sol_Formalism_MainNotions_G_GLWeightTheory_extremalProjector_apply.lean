-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.extremalProjector_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:16:16.535136+00:00
-- url     : https://prove2.me/submissions/18948d89-71b6-48bb-88d0-f64e4f8e9feb

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (c : Fin n) (L : ℕ) (u : V) :
    extremalProjector E c L u = ∑ q ∈ range (L + 1), extremalProjectorCoeff K c.val q • casimirPower E c (Iio c) q u := by
  unfold extremalProjector casimirPowerScaled
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_smul]
  rfl
end Formalism.MainNotions.G.GLWeightTheory
