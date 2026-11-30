-- Prove2me | Definitions.hex_93.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AtPiEqRescale
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AtPiEqRescale
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:36:10.896081+00:00
-- url     : https://prove2.me/theorems/93f99d45-8d05-52f3-9a1c-3bb3effa8ef6
-- title:
--   At Pi Eq Rescale
-- statement:
--   Definitions and structural lemmas for At Pi Eq Rescale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AtPiEqRescale.lean

import Definitions.hex_09.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InParamMap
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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)
end Formalism.MainNotions.FormalGroupSystem.Pf


