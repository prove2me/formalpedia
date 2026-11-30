-- Prove2me | Definitions.hex_ca.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeConditionOfAdm
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeConditionOfAdm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:48:30.417384+00:00
-- url     : https://prove2.me/theorems/caa0a17a-3f54-5657-b607-7a1063ec7b84
-- title:
--   Hecke Condition Of Adm
-- statement:
--   Definitions and structural lemmas for Hecke Condition Of Adm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeConditionOfAdm.lean

import Definitions.hex_33.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkEsymmSmul
import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
end Formalism.MainNotions.FormalGroupSystem.Pf


