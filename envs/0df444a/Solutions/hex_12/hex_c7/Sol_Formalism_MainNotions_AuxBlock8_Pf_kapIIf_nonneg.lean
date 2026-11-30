-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.kapIIf_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:13:37.627791+00:00
-- url     : https://prove2.me/submissions/1f871c21-6825-4776-b00d-56ba341ba81f

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (K : Consts) (hK : K.Nonneg) (L : SizeData₂ D) (N : ℕ) : 0 ≤ kapIIf K L N := by
  have hk : 0 ≤ K.kII := hK.2.2.1
  have hx : 0 < L.sc.x := lt_trans zero_lt_one L.sc.one_lt_alt
  unfold kapIIf
  exact le_min zero_le_one (by positivity)
end Formalism.MainNotions.AuxBlock8.Pf
