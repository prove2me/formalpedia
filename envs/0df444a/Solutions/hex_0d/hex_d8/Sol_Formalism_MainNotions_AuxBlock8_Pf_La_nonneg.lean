-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.La_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:19:33.721683+00:00
-- url     : https://prove2.me/submissions/d41b401c-b654-43ed-b3b1-22dfa6ecfb5d

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_07.hex_7b.Thm_Formalism_MainNotions_AuxBlock8_Pf_two_le_a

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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (K : Consts) (hK : K.Nonneg) (s : Scale) : 0 ≤ La K s := by
  have h0 := hK.1
  have ha := two_le_a s
  unfold La
  have hl : 0 ≤ Real.log s.a := Real.log_nonneg (by linarith)
  exact mul_nonneg (mul_nonneg h0 (sq_nonneg _)) hl
end Formalism.MainNotions.AuxBlock8.Pf
