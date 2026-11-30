-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatW.UPi.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:42:09.620778+00:00
-- url     : https://prove2.me/submissions/e84ba97d-53d3-4541-84d6-ed6fbd067c88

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
theorem _root_.solution {p : ℕ} {g h : LetA O n} (hg : UPi p g) (hh : UPi p h) : UPi p (g * h) := by
  obtain ⟨u, m, r, rfl⟩ := hg
  obtain ⟨u', m', r', rfl⟩ := hh
  refine ⟨u * u', m + m', (u : LetA O n) * letπ ^ m * r' + r * ((u' : LetA O n) * letπ ^ m') +
    ((p : ℕ) : LetA O n) * r * r', ?_⟩
  rw [Units.val_mul, pow_add]
  ring
end UPi
end Formalism.MainNotions.UnusedSlot80.SatW
