-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.posAdd_cdist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:12:31.82882+00:00
-- url     : https://prove2.me/submissions/bbe39146-63f8-4824-9bbe-182e783c4e0c

import Definitions.hex_a4.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InitialLevelFormula
import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {n' : ℕ} (x y : Fin n') : posAdd x (cdist x y) = y := by
  apply Fin.ext
  show (x.val + (y.val + n' - x.val) % n') % n' = y.val
  rw [Nat.add_mod_mod]
  have h : x.val + (y.val + n' - x.val) = y.val + n' := by
    have := x.isLt
    omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
end Formalism.MainNotions.flipOneThree.Pf
