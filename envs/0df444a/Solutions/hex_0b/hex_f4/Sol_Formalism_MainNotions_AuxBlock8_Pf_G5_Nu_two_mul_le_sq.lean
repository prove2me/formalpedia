-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.two_mul_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:16.310649+00:00
-- url     : https://prove2.me/submissions/ee8d0dca-4f50-4b2f-a28b-d6848adbd21b

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts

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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (x : ℝ) (h : 16 ≤ x) : 2 * x ≤ x ^ 2 := by nlinarith
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
