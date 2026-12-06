-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Down.hL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:42.460644+00:00
-- url     : https://prove2.me/submissions/09b76df3-1240-4519-887c-d9e541b93b3f

import Definitions.hex_82.hex_78.Def_Formalism_PieriBlockIdeals_StatementDown
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_32.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ColumnsPieriSkeleton
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Definitions.hex_0a.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsLinkage
import Theorems.hex_79.hex_3c.Thm_Formalism_CohomologicalDescent_Down_hLG
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Down
theorem solution : LD.LemmaDLast := by
  unfold LD.LemmaDLast
  intro l p q w M lam2 hl ha hb eL hE i μ hμ
  exact hLG l p q w M lam2 (fun _ => 0) hl ha hb antitone_const _ eL (fun μ2 _ => hE μ2) i μ hμ le_rfl
