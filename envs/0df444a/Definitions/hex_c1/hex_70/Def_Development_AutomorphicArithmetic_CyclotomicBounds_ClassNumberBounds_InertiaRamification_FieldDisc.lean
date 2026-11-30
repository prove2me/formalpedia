-- Prove2me | Definitions.hex_c1.hex_70.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDisc
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDisc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:56.480245+00:00
-- url     : https://prove2.me/theorems/c1701071-a8bd-5c6c-8af1-e082faedbcc3
-- title:
--   Field Disc
-- statement:
--   Definitions and structural lemmas for Field Disc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/FieldDisc.lean

import Definitions.hex_d9.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Ram
open NumberField
open scoped Pointwise
variable (E : Type*) [Field E] [NumberField E]
end KStar.Ram


