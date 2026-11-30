-- Prove2me | Definitions.hex_3e.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirC
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvKirC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:07:24.046415+00:00
-- url     : https://prove2.me/theorems/3e133e55-4a51-5926-9e21-d85382418f45
-- title:
--   LConv Kir C
-- statement:
--   Definitions and structural lemmas for LConv Kir C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKirC.lean

import Mathlib
import Definitions.hex_0b.hex_d3.Def_Development_DiscreteGroups_GlobalIrreducibility_ContinuousKinv2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.PRep
namespace DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k]
end DiscreteGroups.sglob.LConvKir


