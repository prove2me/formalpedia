-- Prove2me | solution 1 for GlobalTheory.EX.BoxH.realBox
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:48:58.822921+00:00
-- url     : https://prove2.me/submissions/361d53ac-15a8-44a3-984e-d5ea1cccdc11

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_1f.hex_c3.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ExplicitFormulaErrorOfHostConditions
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Theorems.hex_7e.hex_58.Thm_GlobalTheory_EX_BoxH_real_ne_zero
import Theorems.hex_b4.hex_a0.Thm_GlobalTheory_EX_BoxW_real_ne_zero
import Theorems.hex_70.hex_ef.Thm_GlobalTheory_EX_isCharH_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory NumberField
namespace GlobalTheory.EX
namespace BoxH
theorem _root_.solution {R : Ranks} {H : Host R} {Y eps : ℝ} (h : BoxH H Y eps) : RealBox H.toHostRaw :=
  fun _ _ χ hχ hr hN β hβ _ => h.real_ne_zero χ ((isCharH_iff H χ).2 hχ) hr hN β hβ
end BoxH
end GlobalTheory.EX
