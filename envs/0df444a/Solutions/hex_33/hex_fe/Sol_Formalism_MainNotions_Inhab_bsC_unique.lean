-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.bsC_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:29:36.640005+00:00
-- url     : https://prove2.me/submissions/17f37293-4703-45dd-bbf1-dff24ce48528

import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
import Theorems.hex_38.hex_53.Thm_Formalism_MainNotions_Inhab_bsC_add_nsmul
import Theorems.hex_59.hex_68.Thm_Formalism_MainNotions_Inhab_bsC_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.BasicNotions.Examples₂
variable {N : ℕ} [NeZero N]
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (h x x' : ZMod N) (i : ℕ) (e : bsC h x' = bsC h x + i • h) : bsC h x' = bsC h x := by
  rw [← bsC_idem h x', e, bsC_add_nsmul, bsC_idem]
end Formalism.MainNotions.Inhab
