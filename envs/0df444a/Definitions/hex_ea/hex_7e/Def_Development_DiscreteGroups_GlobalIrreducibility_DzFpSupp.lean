-- Prove2me | Definitions.hex_ea.hex_7e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:53:45.895128+00:00
-- url     : https://prove2.me/theorems/ea7eed20-a797-5a2d-a6fe-6301e5551119
-- title:
--   Dz Fp Supp
-- statement:
--   Definitions and structural lemmas for Dz Fp Supp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSupp.lean

import Mathlib
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
namespace DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k]
end DiscreteGroups.sglob.DzFp


