-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.cfl_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:12.970269+00:00
-- url     : https://prove2.me/submissions/76b0860e-cfaf-46a3-b636-f029c33a233f

import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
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
theorem _root_.solution (D : D7) (s : Scale) (C : ℝ) (hC : 0 ≤ C) : 0 ≤ cfl D s C := by
  unfold cfl
  have hla : 0 ≤ Real.log s.a := Real.log_nonneg (sc_one_lt_a s).le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (add_nonneg (mul_nonneg (by positivity) hla) (by positivity))
end Formalism.MainNotions.AuxBlock8.Pf.G5
