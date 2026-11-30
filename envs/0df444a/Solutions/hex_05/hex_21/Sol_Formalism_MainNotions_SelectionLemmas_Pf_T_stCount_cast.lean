-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.T.stCount_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:47:06.120134+00:00
-- url     : https://prove2.me/submissions/87718616-3a4f-4485-bf92-6d4f3dade581

import Definitions.hex_f3.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_WindowSmall
import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
theorem _root_.solution {n n' : ℕ} (h : n = n') (la : Fin n' → ℤ) :
    stCount n (fun l => la (Fin.cast h l)) = stCount n' la := by
  subst h; rfl
end Formalism.MainNotions.SelectionLemmas.Pf.T
