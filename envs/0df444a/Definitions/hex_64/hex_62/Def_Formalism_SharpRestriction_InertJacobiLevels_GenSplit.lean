-- Prove2me | Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
-- name    : Formalism_SharpRestriction_InertJacobiLevels_GenSplit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:58:20.041489+00:00
-- url     : https://prove2.me/theorems/6462bf99-e644-50df-b126-b4a03ef13bb9
-- title:
--   Gen Split
-- statement:
--   Definitions and structural lemmas for Gen Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/GenSplit.lean

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {s B : ℕ} (A : Arith B (4 * (2 * s + 15) * 9 + 1))
end Formalism.MainNotions.Inhab
end


