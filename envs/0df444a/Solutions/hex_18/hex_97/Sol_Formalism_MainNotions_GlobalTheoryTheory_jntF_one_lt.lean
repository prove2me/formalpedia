-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.jntF_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:49:58.183417+00:00
-- url     : https://prove2.me/submissions/3178efaa-705f-4046-b07f-f7180b99f719

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (a : ℝ) : (1 : ℝ) < max 2 (a + 1) :=
  lt_of_lt_of_le one_lt_two (le_max_left _ _)
end Formalism.MainNotions.GlobalTheoryTheory
