-- Prove2me | solution 1 for P2M_Formalism_MainNotions_AuxBlock8_Pf_b__eq_59e747ba7c53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:08:21.681574+00:00
-- url     : https://prove2.me/submissions/c50b0b51-c67e-49a2-a936-5f4a68bdd88f

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (s : Scale) : s.b' = s.x * Real.exp (s.x ^ s.eps - s.x ^ (s.eps / 3)) := by
  unfold Scale.b' Scale.a Scale.b Scale.X' Scale.L
  rw [Real.exp_sub]; ring
end Formalism.MainNotions.AuxBlock8.Pf
