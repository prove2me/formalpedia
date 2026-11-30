-- Prove2me | Definitions.hex_82.hex_61.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CycDifferent
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CycDifferent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:47.606205+00:00
-- url     : https://prove2.me/theorems/8261f385-1bcd-4b73-ba42-8abffcdcd133
-- title:
--   Cyc Different
-- statement:
--   Definitions and structural lemmas for Cyc Different, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CycDifferent.lean

import Definitions.hex_aa.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_BridgeDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Ram
open NumberField DirichletCharacter IsCyclotomicExtension.Rat
open scoped Pointwise
variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
end KStar.Ram


