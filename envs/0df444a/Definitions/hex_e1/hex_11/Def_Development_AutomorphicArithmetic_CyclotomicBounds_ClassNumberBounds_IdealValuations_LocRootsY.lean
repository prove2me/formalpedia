-- Prove2me | Definitions.hex_e1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:02:07.985379+00:00
-- url     : https://prove2.me/theorems/e1118f5c-d810-4f11-8c65-0a26a012f456
-- title:
--   Loc Roots Y
-- statement:
--   Definitions and structural lemmas for Loc Roots Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocRootsY.lean

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_7c.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRootCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar.TotallyRealRoots
namespace KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
noncomputable def lrO (l : ℕ) [Fact l.Prime] : ValuationSubring (PadicAlgCl l) :=
  (Valued.v : Valuation (PadicAlgCl l) NNReal).valuationSubring
end KStar.IdealValuations


