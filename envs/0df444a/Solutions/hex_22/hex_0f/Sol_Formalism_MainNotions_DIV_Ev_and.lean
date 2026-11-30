-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Ev.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:28:01.586137+00:00
-- url     : https://prove2.me/submissions/a4142bab-7d90-4a13-ab86-199a5a5adaa2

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
theorem _root_.solution {P Q : ∀ x, Fm.x1 < x → Fm.Ix x → Prop} (hP : Ev Fm P) (hQ : Ev Fm Q) :
    Ev Fm fun x hx i => P x hx i ∧ Q x hx i := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  unfold Ev
  exact ⟨max a b, fun x hx h1 i =>
    ⟨ha x (le_trans (le_max_left _ _) hx) h1 i, hb x (le_trans (le_max_right _ _) hx) h1 i⟩⟩
end Ev
end Formalism.MainNotions.DIV
