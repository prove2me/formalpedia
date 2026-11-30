-- Prove2me | Definitions.hex_25.hex_64.Def_Development_EtaleCohomology_DivisorCycles_FinSubOf
-- name    : Development_EtaleCohomology_DivisorCycles_FinSubOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:47:39.472164+00:00
-- url     : https://prove2.me/theorems/2564a78c-d827-5274-a8d8-62f2ea116777
-- title:
--   Fin Sub Of
-- statement:
--   Definitions and structural lemmas for Fin Sub Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinSubOf.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
namespace LateralTheory.DivDb.FiniteSubrepresentation
variable {K : Type} [Field K] {N n : ℕ}
end LateralTheory.DivDb.FiniteSubrepresentation


