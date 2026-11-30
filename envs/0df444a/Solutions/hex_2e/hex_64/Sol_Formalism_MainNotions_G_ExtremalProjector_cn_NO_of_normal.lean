-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.cn_NO_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:39.966768+00:00
-- url     : https://prove2.me/submissions/a5cb526b-52fb-46dc-b5c0-e5c2aa7dc576

import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution {ord : List (Fin n × Fin n)} (h : NormalOrder n ord) : NO n 0 ord := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold NO
  exact ⟨h1, fun ab hab => ⟨Nat.zero_le _, h2 ab hab⟩, fun a b _ hab => h3 a b hab,
    fun a b c _ hab hbc => h4 a b c hab hbc⟩
end Formalism.MainNotions.G.ExtremalProjector
