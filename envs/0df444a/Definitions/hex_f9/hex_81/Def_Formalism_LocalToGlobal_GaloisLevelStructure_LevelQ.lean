-- Prove2me | Definitions.hex_f9.hex_81.Def_Formalism_LocalToGlobal_GaloisLevelStructure_LevelQ
-- name    : Formalism_LocalToGlobal_GaloisLevelStructure_LevelQ
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:00:24.635477+00:00
-- url     : https://prove2.me/theorems/f9813c4d-d4f4-57f9-8aa0-cd51992b02d0
-- title:
--   Level Q
-- statement:
--   Definitions and structural lemmas for Level Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/LevelQ.lean

import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace Formalism.L2
variable {D : D7} {C : Host.CharFrame D} {nch : NChoice D}
end Formalism.L2


