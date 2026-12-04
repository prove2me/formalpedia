-- Prove2me | Definitions.hex_08.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_IsRowFixConj
-- name    : Development_DiscreteGroups_GlobalIrreducibility_IsRowFixConj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:04:49.268101+00:00
-- url     : https://prove2.me/theorems/08e64716-679b-5439-b2fc-6fd658a7384a
-- title:
--   Is Row Fix Conj
-- statement:
--   Definitions and structural lemmas for Is Row Fix Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/IsRowFixConj.lean

import Mathlib
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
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
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
namespace DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
end DiscreteGroups.sglob.DzFe


