-- Prove2me | Definitions.hex_97.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_PowComp
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_PowComp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:21.381843+00:00
-- url     : https://prove2.me/theorems/975998ba-a847-586f-ad8e-c67b66d974a4
-- title:
--   Pow Comp
-- statement:
--   Definitions and structural lemmas for Pow Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/PowComp.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
import Definitions.hex_09.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_SeparableOfMap
import Definitions.hex_91.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmCent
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
variable {O S k R : Type} [CommRing O] [CommRing S] [Algebra O S] [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
end
end UpperTheory.ConvolutionTheory.D


