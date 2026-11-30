-- Prove2me | Definitions.hex_48.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
-- name    : Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:33:23.422127+00:00
-- url     : https://prove2.me/theorems/48474fb5-6ec0-5c68-b761-2b64978036b1
-- title:
--   Good Col UInv
-- statement:
--   Definitions and structural lemmas for Good Col UInv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/GoodColUInv.lean

import Definitions.hex_c3.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_MulRowOfGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
namespace DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
end DiscreteGroups.sglob.LConvGenM


