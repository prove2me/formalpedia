-- Prove2me | Definitions.hex_30.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrderedFlagDiagonal
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrderedFlagDiagonal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:45.660387+00:00
-- url     : https://prove2.me/theorems/3043d280-c0db-41f9-8b49-e22d63930322
-- title:
--   Ordered Flag Diagonal
-- statement:
--   Definitions and structural lemmas for Ordered Flag Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OrderedFlagDiagonal.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.Reformulated.B.OrderedFlagDiagonal
abbrev M4 (R : Type) : Type := Matrix (Fin 4) (Fin 4) R
variable {K : Type} [Field K]
end UpperTheory.Reformulated.B.OrderedFlagDiagonal


