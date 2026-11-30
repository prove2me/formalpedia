-- Prove2me | solution 1 for P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_X___eq_8473c541636f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:09:47.003239+00:00
-- url     : https://prove2.me/submissions/a64d3194-9f54-48e3-8e98-ec06c3076277

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Theorems.hex_52.hex_93.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_w___pos_019f657605b7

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
theorem _root_.solution (s : Scale) (n : ℕ) (hn : 1 ≤ n) : s.w'' n * s.X'' n = s.a := by
  have hw := (sc_w''_pos s n hn).ne'
  unfold Scale.X''
  field_simp
end Formalism.MainNotions.AuxBlock8.Pf.G5
