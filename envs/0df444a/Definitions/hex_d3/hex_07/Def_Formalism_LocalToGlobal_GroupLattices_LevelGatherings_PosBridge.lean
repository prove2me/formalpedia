-- Prove2me | Definitions.hex_d3.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosBridge
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosBridge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:30:27.954875+00:00
-- url     : https://prove2.me/theorems/d307dd8c-37e5-53e9-af3a-32efdf71a5e9
-- title:
--   Pos Bridge
-- statement:
--   Definitions and structural lemmas for Pos Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/PosBridge.lean

import Definitions.hex_bb.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosCompatOfBase
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.FrobeniusOrbits
namespace Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.G


