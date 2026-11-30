-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mem_generatedSubmodule_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:36:15.414341+00:00
-- url     : https://prove2.me/submissions/f0b0d36b-a014-447d-9d04-319f3f066fcf

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (x : V) : x ∈ generatedSubmodule E x := Submodule.subset_span ⟨1, (Umon E).one_mem, rfl⟩
end Formalism.MainNotions.G.GLWeightTheory
