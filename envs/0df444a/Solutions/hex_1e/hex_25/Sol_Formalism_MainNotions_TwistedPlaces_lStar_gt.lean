-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.lStar_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:34:37.65288+00:00
-- url     : https://prove2.me/submissions/4254d509-63bc-46f5-99a1-76cf11dafb56

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (P : ParameterChoice' D L) : L.sc.b' < lStar L := by
  have h : L.sc.b' + L.Sc + L.etaSz + L.sc.b / lStar L < lStar L := P.lstar1
  have := L.Sc_pos; have := L.etaSz_pos
  have : 0 ≤ L.sc.b / lStar L := div_nonneg (by linarith [one_le_b L]) (lStar_pos L).le
  linarith
end Formalism.MainNotions.TwistedPlaces
