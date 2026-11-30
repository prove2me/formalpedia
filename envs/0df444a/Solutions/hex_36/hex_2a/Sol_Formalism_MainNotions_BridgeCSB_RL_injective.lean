-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.RL_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:30:05.38946+00:00
-- url     : https://prove2.me/submissions/d8e3954d-7c64-461f-bcb3-a4a73bcc1bd4

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_61.hex_eb.Thm_Formalism_MainNotions_BridgeCSB_unrealify_RL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : Function.Injective (RL (k := k) (r := r)) := fun X Y h => by
  rw [← unrealify_RL X, ← unrealify_RL Y, h]
end Formalism.MainNotions.BridgeCSB
