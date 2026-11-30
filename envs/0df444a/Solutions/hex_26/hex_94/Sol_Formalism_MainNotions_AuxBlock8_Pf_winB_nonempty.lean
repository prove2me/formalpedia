-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.winB_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:28.321868+00:00
-- url     : https://prove2.me/submissions/8d966505-8a05-47a1-b5ee-54232ea520f7

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_de.hex_02.Thm_Formalism_MainNotions_AuxBlock8_Pf_Icc_ceil_floor_nonempty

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
theorem _root_.solution (K : Consts) (Cm : ℝ) (N : NumMean D L K Cm) : (winB D K L.sc).Nonempty := Icc_ceil_floor_nonempty _ _ N.winB
end Formalism.MainNotions.AuxBlock8.Pf
