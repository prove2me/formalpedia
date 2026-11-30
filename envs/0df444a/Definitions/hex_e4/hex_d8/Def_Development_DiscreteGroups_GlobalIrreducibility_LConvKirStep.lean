-- Prove2me | Definitions.hex_e4.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirStep
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvKirStep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:18:48.587134+00:00
-- url     : https://prove2.me/theorems/e4d8efc6-82d0-581b-b216-20fdb5e73cea
-- title:
--   LConv Kir Step
-- statement:
--   Definitions and structural lemmas for LConv Kir Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKirStep.lean

import Mathlib
import Definitions.hex_3e.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirC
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
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.PRep ValuativeRel
namespace DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end DiscreteGroups.sglob.LConvKir


