-- Prove2me | solution 1 for Formalism.HN.frame_theorem_log_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:37:54.034137+00:00
-- url     : https://prove2.me/submissions/02b1c0b6-6565-493a-80b2-158140aaf814

import Definitions.hex_a6.hex_3e.Def_Formalism_HarderNarasimhan_StatementFrameF
import Definitions.hex_83.hex_22.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FrameHermSharpB
import Definitions.hex_a9.hex_46.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FrameLinearAlgebraFirst
import Definitions.hex_89.hex_04.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TheoremFSharp
import Theorems.hex_b9.hex_4a.Thm_Formalism_HN_frame_theorem_sharp
import Theorems.hex_b2.hex_96.Thm_Formalism_HN_theoremF_of_sharp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Finset Formalism.CorankShareLayerCake.FR
noncomputable section
open Formalism Formalism.HN
namespace Formalism.HN
theorem _root_.solution : TheoremF := theoremF_of_sharp frame_theorem_sharp
end Formalism.HN
