-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.le_prod_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:00.538846+00:00
-- url     : https://prove2.me/submissions/4b7b3c85-c98b-4fc1-975b-977fff6babd0

import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
import Definitions.hex_37.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBound
import Theorems.hex_93.hex_6f.Thm_Formalism_MainNotions_GramProductBounds_one_le_prod_max

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution {ι : Type} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∈ s) (f : ι → ℝ) :
    max 1 (f a) ≤ ∏ l ∈ s, max 1 (f l) := by
  rw [← Finset.mul_prod_erase s _ ha]
  exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) (one_le_prod_max _ _)
end Formalism.MainNotions.GramProductBounds
