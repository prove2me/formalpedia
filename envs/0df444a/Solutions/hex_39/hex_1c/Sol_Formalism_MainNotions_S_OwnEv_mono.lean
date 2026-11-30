-- Prove2me | solution 1 for Formalism.MainNotions.S.OwnEv.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:58:29.076129+00:00
-- url     : https://prove2.me/submissions/6a731e57-4f23-4f35-85e8-f5fe5f46e855

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.MainNotions
variable {eps : ℝ}
namespace Formalism.MainNotions.S
namespace OwnEv
theorem _root_.solution {Fm : FamP eps} {P Q : ℝ → ℝ → ∀ x, Fm.Ix x → Prop}
    (h : ∀ C' Cl x i, P C' Cl x i → Q C' Cl x i) (hP : OwnEv Fm P) : OwnEv Fm Q := by
  obtain ⟨x0, hx⟩ := hP
  exact ⟨x0, fun x hx' i => h _ _ _ _ (hx x hx' i)⟩
end OwnEv
end Formalism.MainNotions.S
