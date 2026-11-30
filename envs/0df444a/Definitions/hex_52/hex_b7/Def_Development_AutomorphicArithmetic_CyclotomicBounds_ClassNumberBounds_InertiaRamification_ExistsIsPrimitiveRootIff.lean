-- Prove2me | Definitions.hex_52.hex_b7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsIsPrimitiveRootIff
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsIsPrimitiveRootIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:41:48.7749+00:00
-- url     : https://prove2.me/theorems/52b76357-94b9-5fac-8e4e-b1944bf1b470
-- title:
--   Exists Is Primitive Root Iff
-- statement:
--   Definitions and structural lemmas for Exists Is Primitive Root Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ExistsIsPrimitiveRootIff.lean

import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
import Definitions.hex_bc.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDisc
import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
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


