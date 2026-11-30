-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.le_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:41.514619+00:00
-- url     : https://prove2.me/submissions/7ac364be-9f0a-473a-accd-942f307846c3

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution {x a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : x ≤ a ∨ x ≤ b ∨ x ≤ c ∨ x ≤ d ∨ x ≤ e) : x ≤ a + b + c + d + e := by
  rcases h with h | h | h | h | h <;> linarith
end Formalism.MainNotions.N.LocalShareBounds
