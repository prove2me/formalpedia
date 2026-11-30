-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.r_le_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:09.285674+00:00
-- url     : https://prove2.me/submissions/f45720c0-605a-4a56-85c9-9c397e17b4b1

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : (D.R.r : ℝ) ≤ D.R.N D.R.m := by
  have hm : D.R.m ≤ D.R.m * (D.R.t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h' : D.R.r ≤ D.R.N D.R.m := by
    unfold Formalism.BasicNotions.Ranks.r Formalism.BasicNotions.Ranks.N
    omega
  exact_mod_cast h'
end Formalism.MainNotions.TwistedPlaces
