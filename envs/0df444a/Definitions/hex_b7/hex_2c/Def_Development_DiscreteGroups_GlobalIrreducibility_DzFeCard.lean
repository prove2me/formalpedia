-- Prove2me | Definitions.hex_b7.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCard
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzFeCard
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:20:53.571725+00:00
-- url     : https://prove2.me/theorems/b72ca2db-9fc7-5e84-a239-c81a5ae4c380
-- title:
--   Dz Fe Card
-- statement:
--   Definitions and structural lemmas for Dz Fe Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCard.lean

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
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
open GlobalTheory.GLq Matrix
open scoped Classical
namespace DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
end DiscreteGroups.sglob.DzFe


