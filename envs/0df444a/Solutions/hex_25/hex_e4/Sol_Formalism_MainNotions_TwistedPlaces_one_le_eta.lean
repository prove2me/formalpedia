-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.one_le_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:55:20.689264+00:00
-- url     : https://prove2.me/submissions/c0786596-0150-451c-9ba3-af36faf96c38

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_7d.hex_b6.Thm_Formalism_MainNotions_TwistedPlaces_t_ge_one
import Theorems.hex_b7.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_t_le_eta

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
theorem _root_.solution (P : ParameterChoice' D L) : 1 ≤ L.etaSz := (t_ge_one D).trans (t_le_eta L P)
end Formalism.MainNotions.TwistedPlaces
