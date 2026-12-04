-- Prove2me | Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
-- name    : Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:58:24.790891+00:00
-- url     : https://prove2.me/theorems/54a056d4-fb28-567d-9eae-27f70ee30012
-- title:
--   RBLam
-- statement:
--   Definitions and structural lemmas for RBLam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBLam.lean

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Theorems.hex_64.hex_91.Thm_GZeroLogBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
namespace Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
end Formalism.L2.DIV.Cons
end


