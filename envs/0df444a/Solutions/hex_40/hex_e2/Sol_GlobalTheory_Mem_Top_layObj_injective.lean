-- Prove2me | solution 1 for GlobalTheory.Mem.Top.layObj_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:34.665293+00:00
-- url     : https://prove2.me/submissions/a0a5559c-c687-4dae-a8a8-d6001e00758f

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
namespace GlobalTheory.Mem.Top
theorem _root_.solution {D : D7} : Function.Injective (layObj (D := D)) := by
  intro Y Y' H
  cases Y; cases Y'
  cases H
  rfl
end GlobalTheory.Mem.Top
