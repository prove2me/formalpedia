-- Prove2me | solution 1 for P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_one_le_X__260d2170514e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:10:00.155499+00:00
-- url     : https://prove2.me/submissions/a6484122-baa1-40bf-89b0-55d04fb6e999

import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (s : Scale) : 1 ≤ s.X' := by
  unfold Scale.X'; exact Real.one_le_exp (Real.rpow_nonneg (sc_x_pos s).le _)
end Formalism.MainNotions.AuxBlock8.Pf.G5
