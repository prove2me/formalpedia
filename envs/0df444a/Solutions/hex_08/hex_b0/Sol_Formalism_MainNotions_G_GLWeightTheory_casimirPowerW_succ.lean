-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:34:45.317432+00:00
-- url     : https://prove2.me/submissions/12e477c2-2fbe-410f-9c3e-ef73723a5f23

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
import Theorems.hex_33.hex_86.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirConjugation_apply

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
theorem _root_.solution (E : GLOps n K V) (c : Fin n) (s : Finset (Fin n)) (q : ℕ) :
    casimirPower E c s (q + 1) = ∑ i ∈ s, E c i * casimirPower E c s q * E i c := by
  first
  | rw [casimirPower, casimirPower, pow_succ', Module.End.mul_apply, casimirConjugation_apply]
  | unfold casimirPower
    done
end Formalism.MainNotions.G.GLWeightTheory
