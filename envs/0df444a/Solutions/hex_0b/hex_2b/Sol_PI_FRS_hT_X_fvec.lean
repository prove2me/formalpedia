-- Prove2me | solution 1 for PI.FRS.hT_X_fvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:59.085583+00:00
-- url     : https://prove2.me/submissions/3f51a4fa-b9eb-4a45-8e61-b827c641610b

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
import Theorems.hex_60.hex_dc.Thm_PI_FRS_fvec_castSucc
import Theorems.hex_3d.hex_b3.Thm_PI_FRS_fvec_last
import Theorems.hex_9f.hex_b7.Thm_PI_FRS_fe_mem_X
import Theorems.hex_0e.hex_8b.Thm_PI_FRS_hT_X_X
import Theorems.hex_e4.hex_22.Thm_PI_FRS_hT_X_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) {x : S.V} (hx : x ∈ F.X) (m : Fin (r + 1)) :
    S.hT x (F.fvec m) = 0 := by
  induction m using Fin.lastCases with
  | last => rw [fvec_last]; exact hT_X_alt F hx
  | cast k => rw [fvec_castSucc]; exact hT_X_X F hx (fe_mem_X F k)
end PI.FRS
