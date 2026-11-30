-- Prove2me | solution 1 for P2M_GlobalTheory_T_extMap_one__ebe829cfde28
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:27.478328+00:00
-- url     : https://prove2.me/submissions/4a7bd3e1-e82e-4786-98ad-dc6e3735f34f

import Mathlib
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOne
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Theorems.hex_89.hex_7e.Thm_GlobalTheory_ExtOne_extMap_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m : ℕ}, extMap (1 : Matrix (Fin m) (Fin m) ℂ) = ContinuousLinearMap.id ℂ (Ext m) := by
  first | exact @GlobalTheory.ExtOne.extMap_one | exact GlobalTheory.ExtOne.extMap_one | (intros; apply GlobalTheory.ExtOne.extMap_one <;> assumption)
end _root_.GlobalTheory.T
