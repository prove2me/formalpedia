-- Prove2me | Definitions.hex_7f.hex_7e.Def_Development_EtaleCohomology_DivisorCycles_FixScalOf
-- name    : Development_EtaleCohomology_DivisorCycles_FixScalOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:46.624347+00:00
-- url     : https://prove2.me/theorems/7f7eb171-2472-5d7b-ae88-b87d6ecaa22f
-- title:
--   Fix Scal Of
-- statement:
--   Definitions and structural lemmas for Fix Scal Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FixScalOf.lean

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
namespace LateralTheory.DivDb.ScalarFixedPointsUnderAeval
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
end LateralTheory.DivDb.ScalarFixedPointsUnderAeval


