-- Prove2me | Definitions.hex_b3.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMain
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzFeMain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:49:52.199428+00:00
-- url     : https://prove2.me/theorems/b3e31c52-ed2c-55e2-843b-6f2d69df7bd4
-- title:
--   Dz Fe Main
-- statement:
--   Definitions and structural lemmas for Dz Fe Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMain.lean

import Mathlib
import Definitions.hex_3d.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_RhoInvMulSelf
import Definitions.hex_b7.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCard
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
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
namespace DiscreteGroups.sglob.DzFe
end DiscreteGroups.sglob.DzFe


