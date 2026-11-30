-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.two_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:04:30.973314+00:00
-- url     : https://prove2.me/submissions/2baa4f02-f37e-4ff9-b49c-e239aaa4b943

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (s : Scale) : 2 ≤ s.a := by
  have hx : 1 < s.x := s.one_lt_alt
  have hL : 1 ≤ s.L := by
    unfold Scale.L
    exact Real.one_le_rpow hx.le s.eps_pos.le
  have hb : 2 ≤ s.b := by
    unfold Scale.b
    have := Real.add_one_le_exp s.L
    linarith
  unfold Scale.a
  nlinarith
end Formalism.MainNotions.AuxBlock8.Pf
