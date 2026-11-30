-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.RatAlg.Cop.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:05:15.375176+00:00
-- url     : https://prove2.me/submissions/973c9567-9745-46d2-a39b-ef45bf4469cf

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatAlg
variable {R : Type*} [CommRing R]
namespace Formalism.MainNotions.UnusedSlot80.RatAlg
namespace Cop
theorem _root_.solution {t a b : R} (h : Cop t a b) : Cop t b a := by
  obtain ⟨κ, x, y, h⟩ := h
  exact ⟨κ, y, x, by rw [h]; ring⟩
end Cop
end Formalism.MainNotions.UnusedSlot80.RatAlg
