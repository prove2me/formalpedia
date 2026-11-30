-- Prove2me | Definitions.hex_b7.hex_9e.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PairZero
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PairZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:36.505303+00:00
-- url     : https://prove2.me/theorems/b79e4b2a-bbae-5847-9baf-2d9fd5e15222
-- title:
--   Pair Zero
-- statement:
--   Definitions and structural lemmas for Pair Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PairZero.lean

import Definitions.hex_fe.hex_28.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TsumEnormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace DiscreteGroups.T1.G
variable (X : Ctx)
end DiscreteGroups.T1.G
end


