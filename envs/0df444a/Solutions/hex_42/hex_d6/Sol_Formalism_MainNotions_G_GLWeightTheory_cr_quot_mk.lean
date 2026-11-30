-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cr_quot_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:11:42.773572+00:00
-- url     : https://prove2.me/submissions/feab4ebc-3292-4893-9228-a0bf97527401

import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights
import Definitions.hex_a5.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
import Definitions.hex_a5.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirIsotypicNoHigherWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (Z : Submodule K V) (hZ : IsStableUnderOperators E Z) (a b : Fin n) (x : V) :
    cr_quot E Z hZ a b (Z.mkQ x) = Z.mkQ (E a b x) := rfl
end Formalism.MainNotions.G.GLWeightTheory
