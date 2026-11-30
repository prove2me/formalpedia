-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.r_le_two_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:43:05.454144+00:00
-- url     : https://prove2.me/submissions/fb97cc0d-ca95-43e0-8038-f0a48565ec59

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
theorem _root_.solution : (D.R.r : ℝ) ≤ 2 * D.R.k := by
  have h2 := D.R.m_add_three_le_k
  have h' : D.R.r ≤ 2 * D.R.k := by
    unfold Formalism.BasicNotions.Ranks.r
    omega
  exact_mod_cast h'
end Formalism.MainNotions.TwistedPlaces
