-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.sc_one_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:20.290701+00:00
-- url     : https://prove2.me/submissions/842b2f27-a96f-4af6-97fb-3072b1540a4a

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (s : Scale) : 1 ≤ s.b := by
  unfold Scale.b
  exact Real.one_le_exp (Real.rpow_nonneg (sc_x_pos s).le _)
end Formalism.MainNotions.AuxBlock8.Pf
