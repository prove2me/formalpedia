-- Prove2me | Definitions.hex_25.hex_67.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_ValuationOfEntryBounds
-- name    : Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_ValuationOfEntryBounds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T03:33:25.244248+00:00
-- url     : https://prove2.me/theorems/2567cd49-418f-5643-ad88-4d172719c484
-- title:
--   Valuation Of Entry Bounds
-- statement:
--   Definitions and structural lemmas for Valuation Of Entry Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/ValuationOfEntryBounds.lean

import Definitions.hex_b3.hex_2f.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_PlaceInputAllEntries
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds
end Formalism.L2.DIV


