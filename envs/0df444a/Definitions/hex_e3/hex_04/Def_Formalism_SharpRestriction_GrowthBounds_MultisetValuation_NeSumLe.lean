-- Prove2me | Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:54:49.826453+00:00
-- url     : https://prove2.me/theorems/e304d43a-5ba8-59c4-a969-61d40eee5e15
-- title:
--   Ne Sum Le
-- statement:
--   Definitions and structural lemmas for Ne Sum Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean

import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
section Fl
variable {p : ℕ} {G : Formalism.MainNotions.G.GAtP p} (Fl : Formalism.MainNotions.G.Fills G) (v : Fin G.P.nV)
end Fl
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
def ne_CX : ℝ := Real.exp (Real.exp (34 / 3))
end Formalism.MainNotions.FormalGroupSystem.Pf


