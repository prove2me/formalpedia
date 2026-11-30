-- Prove2me | Definitions.hex_11.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaApplyDScale
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaApplyDScale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:41:31.752235+00:00
-- url     : https://prove2.me/theorems/1117b5b8-44b2-5c13-9f35-3fdfa61e313d
-- title:
--   Ea Apply DScale
-- statement:
--   Definitions and structural lemmas for Ea Apply DScale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaApplyDScale.lean

import Definitions.hex_ed.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaDegreeMapDomain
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


