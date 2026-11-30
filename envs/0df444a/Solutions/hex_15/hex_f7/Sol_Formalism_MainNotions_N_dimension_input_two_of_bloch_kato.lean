-- Prove2me | solution 1 for Formalism.MainNotions.N.dimension_input_two_of_bloch_kato
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:31:55.493362+00:00
-- url     : https://prove2.me/submissions/83ca0c9f-2106-4149-a0de-76b9caef1e0c

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_ab.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_DimensionInputTwoOfBlochKato

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (h : Formalism.MainNotions.LocalSituation.Conclusion5 D) : Formalism.MainNotions.BlochKatoDuality.adm2 D := by
  intro l _ K
  exact (h l K).2.2.2.1
end Formalism.MainNotions.N
