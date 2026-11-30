-- Prove2me | Definitions.hex_29.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_R1sExpLowHolds
-- name    : Formalism_SharpRestriction_GrowthBounds_R1sExpLowHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:33:14.758434+00:00
-- url     : https://prove2.me/theorems/2997e672-b180-5f31-811b-2d8efe51d64d
-- title:
--   R1s Exp Low Holds
-- statement:
--   Definitions and structural lemmas for R1s Exp Low Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/R1sExpLowHolds.lean

import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds SelfConjCharts MvPowerSeries
end Formalism.L2.FormalSeriesBounds


