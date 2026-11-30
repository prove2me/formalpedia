-- Prove2me | solution 1 for Formalism.MainNotions.FamP.params_lift_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:12.885722+00:00
-- url     : https://prove2.me/submissions/4e6b10c6-7537-4c4b-83dc-57ff936ff693

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant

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
open Formalism.BasicNotions
open Formalism.MainNotions.FamP
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.FamP
theorem _root_.solution (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) : (Fm.params x hx i).Cj0 = Fm.Cj0 := by
  unfold Cj0; rw [← Fm.params_K x hx i]; rfl
end Formalism.MainNotions.FamP
