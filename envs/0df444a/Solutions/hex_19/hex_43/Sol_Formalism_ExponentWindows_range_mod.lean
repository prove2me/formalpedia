-- Prove2me | solution 1 for Formalism.ExponentWindows.range_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:04:07.882798+00:00
-- url     : https://prove2.me/submissions/48570766-05c3-48f7-a4b1-a4e345449f06

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Theorems.hex_ed.hex_c1.Thm_Formalism_ExponentWindows_range_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (x : ℕ → ℕ) (hmono : StrictMono x) (hx0 : x 0 = 0) (M : ℕ)
    (hM : ∀ m, x (m + M) = x m + n) (y : ℕ) :
    (∃ m, x m = y) ↔ ∃ m, x m = y % n := by
  have := range_shift x hmono hx0 M hM (y % n) (y / n)
  rwa [Nat.mod_add_div'] at this
end Formalism.ExponentWindows
