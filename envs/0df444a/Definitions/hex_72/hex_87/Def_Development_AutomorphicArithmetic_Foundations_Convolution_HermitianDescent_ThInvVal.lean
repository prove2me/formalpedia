-- Prove2me | Definitions.hex_72.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ThInvVal
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ThInvVal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:26:31.357493+00:00
-- url     : https://prove2.me/theorems/728711f5-974f-54d4-9b95-9458edfc8534
-- title:
--   Th Inv Val
-- statement:
--   Definitions and structural lemmas for Th Inv Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/ThInvVal.lean

import Definitions.hex_81.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_UniformExportStatement
import Definitions.hex_1e.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GramBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
section
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
end
end UpperTheory.ConvolutionTheory.D


