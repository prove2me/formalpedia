-- Prove2me | Definitions.hex_22.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmRestNormOfPlace
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmRestNormOfPlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:09:17.092748+00:00
-- url     : https://prove2.me/theorems/22707aea-ccd0-52bc-9707-37322b82d42f
-- title:
--   Nm Rest Norm Of Place
-- statement:
--   Definitions and structural lemmas for Nm Rest Norm Of Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmRestNormOfPlace.lean

import Definitions.hex_93.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmPinvOfPlace
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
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
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
end Formalism.MainNotions.FormalGroupSystem.Pf


