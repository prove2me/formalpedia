-- Prove2me | Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:25.847664+00:00
-- url     : https://prove2.me/theorems/403af09a-38d9-558f-8260-56d36b16477e
-- title:
--   Decay Hypothesis Of Large Constants
-- statement:
--   Definitions and structural lemmas for Decay Hypothesis Of Large Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/DecayHypothesisOfLargeConstants.lean

import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
end Formalism.MainNotions.BridgeLemma
end


