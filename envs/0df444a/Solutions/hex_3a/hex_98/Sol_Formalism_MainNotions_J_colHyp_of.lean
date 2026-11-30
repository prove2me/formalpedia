-- Prove2me | solution 1 for Formalism.MainNotions.J.colHyp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:51:39.224272+00:00
-- url     : https://prove2.me/submissions/8b955e5c-c892-4042-8e0d-a4854f22d60c

import Mathlib
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_f0.hex_f2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Theorems.hex_ed.hex_df.Thm_Formalism_MainNotions_J_splitsF_g

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (h : ColHyp0 D) : ColHyp D := ⟨h.1, splitsF_g D, h.2⟩
end Formalism.MainNotions.J
