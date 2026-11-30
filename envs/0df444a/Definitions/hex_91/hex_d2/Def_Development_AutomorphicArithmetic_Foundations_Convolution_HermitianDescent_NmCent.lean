-- Prove2me | Definitions.hex_91.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmCent
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmCent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:35:04.259056+00:00
-- url     : https://prove2.me/theorems/91d28909-c4b7-55e2-affc-ca5f67a7a840
-- title:
--   Nm Cent
-- statement:
--   Definitions and structural lemmas for Nm Cent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/NmCent.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
section
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
end
end UpperTheory.ConvolutionTheory.D


