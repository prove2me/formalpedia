-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.restriction_compat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:51:41.469354+00:00
-- url     : https://prove2.me/submissions/b755c138-4988-460b-b59c-6eb07c95251e

import Definitions.hex_18.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EnvelopingMonoidPreservesStable
import Definitions.hex_b8.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesLattice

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
theorem _root_.solution (W : Submodule K V) : IsRestrictionOfAlt W 1 1 := fun _ => rfl
end Formalism.MainNotions.G.GLWeightTheory
