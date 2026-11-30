-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.de_pos_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:00.370323+00:00
-- url     : https://prove2.me/submissions/758446a5-0cde-409f-a187-4f0ece83320b

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {L₂ : ℕ} {de : ℝ} (h : L₂ < goodU de) : 0 < de := by
  by_contra hde
  have h1 : 1 / de ≤ 0 := by
    apply div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.1 hde)
  have : goodU de = 0 := by
    unfold goodU
    exact Nat.ceil_eq_zero.2 h1
  omega
end Formalism.MainNotions.Pf14
