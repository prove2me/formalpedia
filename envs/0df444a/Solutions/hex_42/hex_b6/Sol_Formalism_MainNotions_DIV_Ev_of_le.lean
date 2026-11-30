-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Ev.of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:05:05.12816+00:00
-- url     : https://prove2.me/submissions/99fda787-0987-49cb-a12a-6fed7eb4ae03

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.DIV
namespace Ev
theorem _root_.solution {P : ∀ x, Fm.Ix x → Prop} (h : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ i, P x i) : Ev Fm fun x _ i => P x i := by
  obtain ⟨a, ha⟩ := h
  unfold Ev
  exact ⟨a, fun x hx _ i => ha x hx i⟩
end Ev
end Formalism.MainNotions.DIV
