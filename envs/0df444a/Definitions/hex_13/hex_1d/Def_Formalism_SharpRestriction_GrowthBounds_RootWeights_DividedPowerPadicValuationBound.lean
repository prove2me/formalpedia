-- Prove2me | Definitions.hex_13.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerPadicValuationBound
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerPadicValuationBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:43:49.899964+00:00
-- url     : https://prove2.me/theorems/131d32bb-279a-4abb-b0e5-ab08b2a87e29
-- title:
--   Divided Power Padic Valuation Bound
-- statement:
--   Definitions and structural lemmas for Divided Power Padic Valuation Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerPadicValuationBound.lean

import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
end Formalism.MainNotions.G.GLWeightTheory


