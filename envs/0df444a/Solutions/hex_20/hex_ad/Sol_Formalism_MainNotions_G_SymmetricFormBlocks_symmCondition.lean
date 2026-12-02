-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.symmCondition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:38:21.656974+00:00
-- url     : https://prove2.me/submissions/08210f97-b484-4032-890d-9e96bea265c9

import Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
import Definitions.hex_19.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommCondition
import Theorems.hex_89.hex_cb.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_commCondition
import Theorems.hex_f3.hex_48.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restSymm_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (C0 CE1 CE2 : ℝ) (X : Formalism.MainNotions.flipOneThree.Inst) : RestSymm C0 CE1 CE2 X :=
  restSymm_of commCondition C0 CE1 CE2 X
end Formalism.MainNotions.G.SymmetricFormBlocks
