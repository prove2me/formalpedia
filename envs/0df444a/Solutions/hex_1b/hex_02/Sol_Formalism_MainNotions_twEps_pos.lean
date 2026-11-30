-- Prove2me | solution 1 for Formalism.MainNotions.twEps_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:06:56.730994+00:00
-- url     : https://prove2.me/submissions/358ff679-e4d9-430d-b648-d67dc8a8cc92

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution (D : D7) (i : D.ntw.Tw) : 0 < twEps D i := by
  unfold twEps
  have hl : (0 : ℝ) < (D.ntw.l i : ℝ) := by exact_mod_cast (D.ntw.lPrime i).out.pos
  positivity
end Formalism.MainNotions
