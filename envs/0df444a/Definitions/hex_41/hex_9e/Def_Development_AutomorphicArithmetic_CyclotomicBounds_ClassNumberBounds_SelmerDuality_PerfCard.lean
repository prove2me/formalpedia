-- Prove2me | Definitions.hex_41.hex_9e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_PerfCard
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_PerfCard
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:26:47.667281+00:00
-- url     : https://prove2.me/theorems/419ea558-95a5-563d-b4c3-a416f6d3c38d
-- title:
--   Perf Card
-- statement:
--   Definitions and structural lemmas for Perf Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/PerfCard.lean

import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Selmer
open Matrix Module
variable {N : ℕ} [NeZero N] {M M' : Type*} [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup M']
  [Module (ZMod N) M']
end KStar.Selmer


