-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cd_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:32:10.43706+00:00
-- url     : https://prove2.me/submissions/0b15e1f8-7d42-45c0-927e-123c05f8b503

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (x y : Fin n') :
    (x.val ≤ y.val ∧ cdist x y = y.val - x.val) ∨ (y.val < x.val ∧ cdist x y = y.val + n' - x.val) := by
  have hx := x.isLt
  have hy := y.isLt
  unfold cdist
  rcases le_or_gt x.val y.val with h | h
  · left
    refine ⟨h, ?_⟩
    rw [show y.val + n' - x.val = (y.val - x.val) + n' by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · right
    exact ⟨h, Nat.mod_eq_of_lt (by omega)⟩
end Formalism.MainNotions.ColumnSystems.Pf
