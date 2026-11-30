-- Prove2me | Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:22:49.198354+00:00
-- url     : https://prove2.me/theorems/c4e3be07-5a04-521b-aec6-6a68a7550d03
-- title:
--   Nm Poly
-- statement:
--   Definitions and structural lemmas for Nm Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/NmPoly.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain UpperTheory.ConvolutionTheory.D
open scoped TensorProduct
section
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ} (σ : R ≃ₐ[k] R)
end


