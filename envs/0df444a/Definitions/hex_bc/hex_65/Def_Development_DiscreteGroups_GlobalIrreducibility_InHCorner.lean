-- Prove2me | Definitions.hex_bc.hex_65.Def_Development_DiscreteGroups_GlobalIrreducibility_InHCorner
-- name    : Development_DiscreteGroups_GlobalIrreducibility_InHCorner
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T06:20:05.139754+00:00
-- url     : https://prove2.me/theorems/bc652fe2-926e-592a-9e43-b01fbfa52b5c
-- title:
--   In HCorner
-- statement:
--   Definitions and structural lemmas for In HCorner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InHCorner.lean

import Mathlib
import Definitions.hex_3d.hex_4f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
namespace DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] {m : ℕ}
end DiscreteGroups.sglob.LConvKir


