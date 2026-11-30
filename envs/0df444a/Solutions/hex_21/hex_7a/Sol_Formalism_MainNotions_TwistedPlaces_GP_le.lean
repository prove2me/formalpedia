-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.GP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:50:26.940968+00:00
-- url     : https://prove2.me/submissions/e3833785-38b3-43d9-a725-ab55c635ac3b

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_a8.hex_8d.Thm_P2M_Formalism_MainNotions_TwistedPlaces_S_le_b__3032aa856e1d
import Theorems.hex_81.hex_e3.Thm_Formalism_MainNotions_TwistedPlaces_placeWeight_add_eta_le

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
variable (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (P : ParameterChoice' D L) : GP L ≤ 10 * L.sc.b' := by
  unfold GP
  have := placeWeight_add_eta_le L P; have := S_le_b' L P
  linarith
end Formalism.MainNotions.TwistedPlaces
