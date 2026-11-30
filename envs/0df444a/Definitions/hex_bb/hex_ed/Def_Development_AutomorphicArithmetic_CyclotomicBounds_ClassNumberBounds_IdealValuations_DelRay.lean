-- Prove2me | Definitions.hex_bb.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_DelRay
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_DelRay
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:54:46.389327+00:00
-- url     : https://prove2.me/theorems/bbed5071-dda9-5373-b144-328becf65eca
-- title:
--   Del Ray
-- statement:
--   Definitions and structural lemmas for Del Ray, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/DelRay.lean

import Definitions.hex_50.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ExistsUnitOfIsDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
end KStar.IdealValuations


