-- Prove2me | Definitions.hex_1e.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GramBasic
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GramBasic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T17:19:06.983612+00:00
-- url     : https://prove2.me/theorems/1e00bb41-b317-5ef6-bfe1-ddafa500ca8e
-- title:
--   Gram Basic
-- statement:
--   Definitions and structural lemmas for Gram Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/GramBasic.lean

import Definitions.hex_81.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_UniformExportStatement
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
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
variable {R L : Type} [CommRing R] [CommRing L] [Algebra R L] {n : ℕ} (B : Module.Basis (Fin n) R L)
end
section
variable {k R A : Type} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] {n : ℕ}
  (b : Module.Basis (Fin n) k A)
end
end UpperTheory.ConvolutionTheory.D


