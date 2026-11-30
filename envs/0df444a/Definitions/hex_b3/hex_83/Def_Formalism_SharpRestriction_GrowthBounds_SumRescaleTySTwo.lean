-- Prove2me | Definitions.hex_b3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_SumRescaleTySTwo
-- name    : Formalism_SharpRestriction_GrowthBounds_SumRescaleTySTwo
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:22:49.011548+00:00
-- url     : https://prove2.me/theorems/b383bc72-8a7d-5dac-b42b-a37b0002fa64
-- title:
--   Sum Rescale Ty STwo
-- statement:
--   Definitions and structural lemmas for Sum Rescale Ty STwo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SumRescaleTySTwo.lean

import Definitions.hex_64.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_CoeffOneAlongCvLg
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
open Formalism.IncomingBounds
namespace SelfConjCharts
variable {C : Type} [Field C]
section MM
variable {V : VF C}
end MM
end SelfConjCharts
end Formalism.L2.FormalSeriesBounds


