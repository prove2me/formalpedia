-- Prove2me | Definitions.hex_cf.hex_3f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_CardCokernelTransposeEqCardKernel
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_CardCokernelTransposeEqCardKernel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:03:01.175237+00:00
-- url     : https://prove2.me/theorems/cf3f6f37-952e-50c8-9026-59b9ee52ba5e
-- title:
--   Card Cokernel Transpose Eq Card Kernel
-- statement:
--   Definitions and structural lemmas for Card Cokernel Transpose Eq Card Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/CardCokernelTransposeEqCardKernel.lean

import Definitions.hex_75.hex_8f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_Frobenius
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
variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]
end KStar.Selmer


