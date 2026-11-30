-- Prove2me | Definitions.hex_0b.hex_d3.Def_Development_DiscreteGroups_GlobalIrreducibility_ContinuousKinv2
-- name    : Development_DiscreteGroups_GlobalIrreducibility_ContinuousKinv2
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:00.397617+00:00
-- url     : https://prove2.me/theorems/0bd3a0e0-a38f-507a-a5c4-404ab087a271
-- title:
--   Continuous Kinv2
-- statement:
--   Definitions and structural lemmas for Continuous Kinv2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ContinuousKinv2.lean

import Mathlib
import Definitions.hex_ab.hex_c6.Def_Development_DiscreteGroups_GlobalIrreducibility_KmatMulKinv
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
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands ValuativeRel Filter Topology
namespace DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
end DiscreteGroups.sglob.LConvKir


