-- Prove2me | solution 1 for Formalism.MainNotions.Pk.EvD.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:05:40.686803+00:00
-- url     : https://prove2.me/submissions/526727f7-9ab8-463d-890b-cdbdb87ca8c7

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
namespace EvD
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {P Q : D7 → Prop} (hP : EvD Fm P) (hQ : EvD Fm Q) :
    EvD Fm fun D => P D ∧ Q D := by
  obtain ⟨x1, h1⟩ := hP
  obtain ⟨x2, h2⟩ := hQ
  exact ⟨max x1 x2, fun x hx i => ⟨h1 x (le_trans (le_max_left _ _) hx) i, h2 x (le_trans (le_max_right _ _) hx) i⟩⟩
end EvD
end Formalism.MainNotions.Pk
