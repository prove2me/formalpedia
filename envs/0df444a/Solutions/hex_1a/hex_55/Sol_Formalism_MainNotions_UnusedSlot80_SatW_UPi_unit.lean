-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatW.UPi.unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:43:34.256056+00:00
-- url     : https://prove2.me/submissions/712a7688-2f66-43f7-8117-4c7c84b24bac

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] {n : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.SatW
namespace UPi
theorem _root_.solution (p : ℕ) (u : (LetA O n)ˣ) : UPi p (u : LetA O n) := by
  refine ⟨u, 0, 0, ?_⟩
  rw [pow_zero, mul_one, mul_zero, add_zero]
end UPi
end Formalism.MainNotions.UnusedSlot80.SatW
